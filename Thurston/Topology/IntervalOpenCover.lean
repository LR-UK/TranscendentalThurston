module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Finite subdivisions subordinate to an open cover -/

open Set Filter Metric Topology Function MeasureTheory
open scoped Interval

namespace Thurston

/-- A closed interval covered by open sets admits a subdivision whose
individual closed subintervals lie in single members of the cover. -/
theorem exists_interval_subdivision_subordinate
    {ι : Type*} (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) {s t : ℝ} (hst : s < t)
    (hCover : Icc s t ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (j : Fin n → ι),
      τ 0 = s ∧ τ (Fin.last n) = t ∧ StrictMono τ ∧
        ∀ i : Fin n, Icc (τ i.castSucc) (τ i.succ) ⊆ U (j i) := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := U) isCompact_Icc hU hCover
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((t - s) / δ))
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have hstep : (t - s) / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn₀).2
    have h := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)
    linarith [mul_comm (n : ℝ) δ]
  let τ (i : Fin (n + 1)) : ℝ := s + (t - s) * ((i.val : ℝ) / n)
  have hs : τ 0 = s := by simp [τ]
  have ht : τ (Fin.last n) = t := by simp [τ, hn₀.ne']
  have hm : StrictMono τ := fun _ _ hij => add_lt_add_right
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hn₀)
      (sub_pos.2 hst)) _
  have hτ (i : Fin (n + 1)) : τ i ∈ Icc s t :=
    ⟨hs ▸ hm.monotone (Fin.zero_le i), ht ▸ hm.monotone (Fin.le_last i)⟩
  have hpiece (i : Fin n) : ∃ j : ι, Icc (τ i.castSucc) (τ i.succ) ⊆ U j := by
    obtain ⟨j, hB⟩ := hball (τ i.castSucc) (hτ _)
    refine ⟨j, fun u hu => hB ?_⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have hdiff : τ i.succ - τ i.castSucc = (t - s) / (n : ℝ) := by
      simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
      ring
    exact (sub_le_sub_right hu.2 _).trans_lt (hdiff ▸ hstep)
  choose j hj using hpiece
  exact ⟨n, τ, j, hs, ht, hm, hj⟩

/-- The adjacent closed subintervals of a nonempty subdivision
cover the interval between its endpoints. -/
theorem exists_mem_subdivision_interval {n : ℕ} (hn : 0 < n)
    (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) {x : ℝ}
    (hx : x ∈ Icc (τ 0) (τ (Fin.last n))) :
    ∃ i : Fin n, x ∈ Icc (τ i.castSucc) (τ i.succ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ht : τ (Fin.last n).castSucc ≤ τ (Fin.last (n + 1)) := hτ (Fin.le_last _)
    by_cases h : τ (Fin.last n).castSucc ≤ x
    · exact ⟨Fin.last n, h, hx.2⟩
    · have hn' : 0 < n := by
        by_contra hZero
        have hZ : n = 0 := by omega
        subst n
        exact h hx.1
      let ρ (i : Fin (n + 1)) := τ i.castSucc
      obtain ⟨i, hi⟩ := ih hn' ρ (fun _ _ h => hτ h) ⟨hx.1, le_of_not_ge h⟩
      exact ⟨i.castSucc, hi⟩

/-- Integrating over adjacent pieces of a subdivision adds up to
the integral over the whole interval. -/
theorem sum_intervalIntegral_subdivision {f : ℝ → ℝ} {n : ℕ}
    (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ)
    (hInt : IntervalIntegrable f MeasureTheory.volume (τ 0) (τ (Fin.last n))) :
    (∑ i : Fin n, ∫ u in (τ i.castSucc)..(τ i.succ), f u) =
      ∫ u in (τ 0)..(τ (Fin.last n)), f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    let ρ (i : Fin (n + 1)) := τ i.castSucc
    let m := τ (Fin.last n).castSucc
    have hm₀ : τ 0 ≤ m := hτ (Fin.zero_le _)
    have hm₁ : m ≤ τ (Fin.last (n + 1)) := hτ (Fin.le_last _)
    have hI₀ : IntervalIntegrable f MeasureTheory.volume (τ 0) m :=
      hInt.mono_set (by rw [uIcc_of_le hm₀, uIcc_of_le (hm₀.trans hm₁)]; exact Icc_subset_Icc le_rfl hm₁)
    have hI₁ : IntervalIntegrable f MeasureTheory.volume m (τ (Fin.last (n + 1))) :=
      hInt.mono_set (by rw [uIcc_of_le hm₁, uIcc_of_le (hm₀.trans hm₁)]; exact Icc_subset_Icc hm₀ le_rfl)
    have hρ := ih ρ (fun _ _ h => hτ h) hI₀
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, ∫ u in (ρ i.castSucc)..(ρ i.succ), f u) +
      (∫ u in m..(τ (Fin.last (n + 1))), f u) = _
    rw [hρ]
    exact intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁

end Thurston
