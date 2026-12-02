module

public import Thurston.Analysis.SmoothSurfacePathApproximation
public import Thurston.Analysis.TransversePathCharts

@[expose] public section

/-! # Comparing smooth and absolutely continuous transverse lengths -/

open Set Filter Function Topology LiZhongQC MeasureTheory
open scoped Manifold ContDiff ENNReal Interval

namespace Thurston

/-- Integrating over adjacent half-open subintervals adds up to
the nonnegative integral over the full interval. -/
theorem sum_setLIntegral_subdivision {f : ℝ → ℝ≥0∞} {n : ℕ}
    (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) :
    (∑ i : Fin n, ∫⁻ u in Ioc (τ i.castSucc) (τ i.succ), f u) =
      ∫⁻ u in Ioc (τ 0) (τ (Fin.last n)), f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    let ρ (i : Fin (n + 1)) := τ i.castSucc
    let m := τ (Fin.last n).castSucc
    have hm₀ : τ 0 ≤ m := hτ (Fin.zero_le _)
    have hm₁ : m ≤ τ (Fin.last (n + 1)) := hτ (Fin.le_last _)
    have hρ := ih ρ (fun _ _ h => hτ h)
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, ∫⁻ u in Ioc (ρ i.castSucc) (ρ i.succ), f u) +
      (∫⁻ u in Ioc m (τ (Fin.last (n + 1))), f u) = _
    have hd : Disjoint (Ioc (τ 0) m) (Ioc m (τ (Fin.last (n + 1)))) :=
      disjoint_left.2 fun _ hu hv => (not_lt_of_ge hu.2) hv.1
    rw [hρ]
    change (∫⁻ u in Ioc (τ 0) m, f u) +
      (∫⁻ u in Ioc m (τ (Fin.last (n + 1))), f u) = _
    rw [← lintegral_union measurableSet_Ioc hd,
      Ioc_union_Ioc_eq_Ioc hm₀ hm₁]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- In one absolutely continuous chart piece, the integral as a real
number agrees with the nonnegative integral in preferred charts. -/
theorem ofReal_intervalIntegral_transverseSpeed_chart
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {Γ : ℝ → X} (hΓ : Continuous Γ)
    (x : X) {a b : ℝ} (hab : a ≤ b)
    (hsrc : MapsTo Γ (Icc a b) (chartAt ℂ x).source)
    (hac : AbsolutelyContinuousOnInterval (chartAt ℂ x ∘ Γ) a b) :
    ENNReal.ofReal (∫ s in a..b, transverseSpeed (q x (chartAt ℂ x (Γ s)))
      (deriv (chartAt ℂ x ∘ Γ) s)) =
      ∫⁻ s in Ioc a b, ENNReal.ofReal
        (transverseSpeed (q (Γ s) (chartAt ℂ (Γ s) (Γ s)))
          (deriv (fun t => chartAt ℂ (Γ s) (Γ t)) s)) := by
  let f := chartAt ℂ x ∘ Γ
  have htarget : MapsTo f (Icc a b) (chartAt ℂ x).target :=
    fun _ hs => (chartAt ℂ x).map_source (hsrc hs)
  have hcont : ContinuousOn (q x ∘ f) (Icc a b) :=
    (hq.2 x).continuousOn.comp
      (by simpa only [uIcc_of_le hab] using hac.continuousOn) htarget
  have hbdd : BddAbove ((fun s => Real.sqrt ‖q x (f s)‖) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (Real.continuous_sqrt.comp_continuousOn hcont.norm)).bddAbove
  obtain ⟨M, hM⟩ := hbdd
  have hI : IntervalIntegrable (fun s => transverseSpeed (q x (chartAt ℂ x (Γ s)))
      (deriv (chartAt ℂ x ∘ Γ) s)) volume a b :=
    intervalIntegrable_transverseSpeed hab hcont hac.intervalIntegrable_deriv_of_finiteDimensional
      (fun s hs => hM ⟨s, hs, rfl⟩)
  rw [intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal hI.1
      (Eventually.of_forall fun s => transverseSpeed_nonneg (q x (f s)) (deriv f s))]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  congr 1
  exact transverseSpeed_chart_path hq hΓ.continuousAt (hsrc (Ioc_subset_Icc_self hs))
    (mem_chart_source ℂ (Γ s))

/-- Smoothing a locally absolutely continuous path increases its
total horizontal variation by an arbitrarily small amount. -/
theorem exists_smooth_surface_path_transverse_bound
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {Γ : ℝ → X} (hΓ : Continuous Γ)
    {a b : ℝ} (hab : a < b) {ε : ℝ} (hε : 0 < ε)
    (hLocal : ∀ s : ℝ, ∃ (x : X) (u v : ℝ), u < s ∧ s < v ∧
      MapsTo Γ (Icc u v) (chartAt ℂ x).source ∧
      AbsolutelyContinuousOnInterval (chartAt ℂ x ∘ Γ) u v) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (x : Fin n → X) (Q : Fin n → ℝ → ℂ)
      (H : ℝ × ℝ → X),
      τ 0 = a ∧ τ (Fin.last n) = b ∧ StrictMono τ ∧
      ContinuousOn H (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, H (0, s) = Γ s) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (t, a) = Γ a ∧ H (t, b) = Γ b) ∧
      (∀ i : Fin n, let J := Icc (τ i.castSucc) (τ i.succ)
        ContDiff ℝ 1 (Q i) ∧ MapsTo (Q i) J (chartAt ℂ (x i)).target ∧
        EqOn (fun s => H (1, s)) ((chartAt ℂ (x i)).symm ∘ Q i) J) ∧
      ENNReal.ofReal (∑ i : Fin n, ∫ s in τ i.castSucc..τ i.succ,
        transverseSpeed (q (x i) (Q i s)) (deriv (Q i) s)) ≤
          (∫⁻ s in Ioc a b, ENNReal.ofReal (transverseSpeed (q (Γ s) (chartAt ℂ (Γ s) (Γ s)))
            (deriv (fun t => chartAt ℂ (Γ s) (Γ t)) s))) + ENNReal.ofReal ε := by
  obtain ⟨n, τ, x, Q, H, h₀, h₁, hτ, hH, hStart, hEnd, hPiece⟩ :=
    exists_smooth_surface_path_approximation hΓ hab (fun x => (hq.2 x).continuousOn) hε hLocal
  refine ⟨n, τ, x, Q, H, h₀, h₁, hτ, hH, hStart, hEnd,
    fun i => ⟨(hPiece i).1, (hPiece i).2.2.1, (hPiece i).2.2.2.1⟩, ?_⟩
  let φ (s : ℝ) := ENNReal.ofReal (transverseSpeed (q (Γ s) (chartAt ℂ (Γ s) (Γ s)))
    (deriv (fun t => chartAt ℂ (Γ s) (Γ t)) s))
  let L (i : Fin n) := ∫ s in τ i.castSucc..τ i.succ,
    transverseSpeed (q (x i) (chartAt ℂ (x i) (Γ s))) (deriv (chartAt ℂ (x i) ∘ Γ) s)
  have hMono (i : Fin n) := (hτ (Fin.castSucc_lt_succ (i := i))).le
  have hL (i : Fin n) : 0 ≤ L i :=
    intervalIntegral.integral_nonneg (hMono i) (fun _ _ => transverseSpeed_nonneg _ _)
  have hI (i : Fin n) : ENNReal.ofReal (L i) = ∫⁻ s in Ioc (τ i.castSucc) (τ i.succ), φ s :=
    ofReal_intervalIntegral_transverseSpeed_chart hq hΓ (x i) (hMono i) (hPiece i).2.1
      (hPiece i).2.2.2.2.1
  have hn : n ≠ 0 := by
    intro hn
    subst n
    exact hab.ne (h₀.symm.trans h₁)
  have he : (∑ _i : Fin n, ε / n) = ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  have hSum : ENNReal.ofReal (∑ i, L i) = ∫⁻ s in Ioc a b, φ s := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hL i)]
    simp_rw [hI]
    rw [sum_setLIntegral_subdivision τ hτ.monotone, h₀, h₁]
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (fun i _ => (hPiece i).2.2.2.2.2))).trans_eq ?_
  rw [Finset.sum_add_distrib, he, ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hL i)) hε.le, hSum]
end Thurston