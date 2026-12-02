module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-! # Local-to-global for variation bounds (L6(g))

If `K · Var(f, [a', b']) ≤ ∫_{(a', b']} g` holds on all subintervals of small intervals around each
point of `[a, b]`, it holds on `[a, b]`: cut `[a, b]` into pieces shorter than a Lebesgue number and
add up (variation and integral are additive over adjacent intervals).

* `const_mul_eVariationOn_le_of_local`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- **Local-to-global for variation bounds.** -/
theorem const_mul_eVariationOn_le_of_local {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    {g : ℝ → ℝ≥0∞} {K : ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ θ ∈ Icc a b, ∃ c d : ℝ, c < θ ∧ θ < d ∧ ∀ a' b' : ℝ, c ≤ a' → a' ≤ b' → b' ≤ d →
      K * eVariationOn f (Icc a' b') ≤ ∫⁻ r in Ioc a' b', g r) :
    K * eVariationOn f (Icc a b) ≤ ∫⁻ r in Ioc a b, g r := by
  choose c d hc hd hcd using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun θ : Icc a b => Ioo (c θ θ.2) (d θ θ.2)) (fun _ => isOpen_Ioo)
    (fun θ hθ => mem_iUnion.2 ⟨⟨θ, hθ⟩, hc θ hθ, hd θ hθ⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hN
  set h := (b - a) / N with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hNpos.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set t : ℕ → ℝ := fun k => a + k * h with ht
  have htN : t N = b := by
    simp only [ht, hh]; field_simp; ring
  have hstep : ∀ k, t (k + 1) = t k + h := fun k => by simp only [ht]; push_cast; ring
  have hmono : ∀ k, t k ≤ t (k + 1) := fun k => by rw [hstep]; linarith
  have hta : ∀ k, a ≤ t k := fun k => by
    simp only [ht]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have htb : ∀ k ≤ N, t k ≤ b := fun k hk => by
    rw [← htN]; simp only [ht]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    nlinarith
  have key : ∀ k ≤ N, K * eVariationOn f (Icc a (t k)) ≤ ∫⁻ r in Ioc a (t k), g r := by
    intro k
    induction k with
    | zero =>
      intro _
      have : t 0 = a := by simp [ht]
      rw [this, Icc_self, eVariationOn.subsingleton f subsingleton_singleton, mul_zero]
      exact bot_le
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      have hk1 := ih hkN
      have htk : t k ∈ Icc a b := ⟨hta k, htb k hkN⟩
      obtain ⟨i, hi⟩ := hleb (t k) htk
      have hsub1 : c i i.2 ≤ t k := (hi (Metric.mem_ball_self hδ)).1.le
      have hsub2 : t (k + 1) ≤ d i i.2 := by
        have hm : t (k + 1) ∈ Metric.ball (t k) δ := by
          rw [Metric.mem_ball, Real.dist_eq, hstep, add_sub_cancel_left, abs_of_nonneg hh0]
          exact hhδ
        exact (hi hm).2.le
      have hpiece := hcd i i.2 (t k) (t (k + 1)) hsub1 (hmono k) hsub2
      have hvar : eVariationOn f (Icc a (t (k + 1))) =
          eVariationOn f (Icc a (t k)) + eVariationOn f (Icc (t k) (t (k + 1))) := by
        have := eVariationOn.Icc_add_Icc f (s := univ) (hta k) (hmono k) (mem_univ _)
        simpa only [univ_inter] using this.symm
      have hint : ∫⁻ r in Ioc a (t (k + 1)), g r =
          (∫⁻ r in Ioc a (t k), g r) + ∫⁻ r in Ioc (t k) (t (k + 1)), g r := by
        rw [← Ioc_union_Ioc_eq_Ioc (hta k) (hmono k)]
        exact lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)
      rw [hvar, hint, mul_add]
      exact add_le_add hk1 hpiece
  have := key N le_rfl
  rwa [htN] at this

end Thurston
