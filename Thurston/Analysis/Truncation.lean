module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

/-! # A smooth radial truncation of the complex plane

`Thurston.Truncation.T ε` is a smooth map `ℂ → ℂ` that vanishes on the closed disc of radius `ε` and
is the identity outside the disc of radius `√2 ε`. Its derivative is bounded independently of `ε`,
since `T ε y = ε T₁(y/ε)`. It is used to prove the Sobolev core of Royden's glueing lemma
(`Thurston/Analysis/RoydenGlueing.lean`). -/

open Real Metric Set Filter Topology

namespace Thurston.Truncation

/-- The cutoff `ρ(‖y‖²)`: `0` for `‖y‖ ≤ 1`, `1` for `‖y‖² ≥ 2`. -/
noncomputable def cut (y : ℂ) : ℝ := smoothTransition (‖y‖ ^ 2 - 1)

/-- The unit truncation `T₁(y) = ρ(‖y‖²) y`. -/
noncomputable def T₁ (y : ℂ) : ℂ := cut y • y

theorem contDiff_T₁ {n : ℕ∞} : ContDiff ℝ n T₁ :=
  ((smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)).smul contDiff_id)

theorem T₁_eq_zero {y : ℂ} (hy : ‖y‖ ≤ 1) : T₁ y = 0 := by
  have : ‖y‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg y]
  simp [T₁, cut, smoothTransition.zero_of_nonpos this]

theorem T₁_eq_self {y : ℂ} (hy : 2 ≤ ‖y‖ ^ 2) : T₁ y = y := by
  have : 1 ≤ ‖y‖ ^ 2 - 1 := by linarith
  simp [T₁, cut, smoothTransition.one_of_one_le this]

theorem fderiv_T₁_of_lt {y : ℂ} (hy : ‖y‖ < 1) : fderiv ℝ T₁ y = 0 := by
  have h : T₁ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hy] with z hz
    exact T₁_eq_zero hz.le
  rw [h.fderiv_eq, fderiv_const_apply]

theorem fderiv_T₁_of_gt {y : ℂ} (hy : 2 < ‖y‖ ^ 2) : fderiv ℝ T₁ y = ContinuousLinearMap.id ℝ ℂ := by
  have h : T₁ =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_lt continuous_const (continuous_norm.pow 2) |>.mem_nhds hy] with z hz
    exact T₁_eq_self hz.le
  rw [h.fderiv_eq, fderiv_id]

/-- The derivative of `T₁` is bounded. -/
theorem exists_bound_fderiv_T₁ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ T₁ y‖ ≤ M := by
  have hc : Continuous (fderiv ℝ T₁) := (contDiff_T₁ (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M₀ 1, le_max_of_le_right zero_le_one, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 2
  · exact (hM₀ y (mem_closedBall_zero_iff.2 hy)).trans (le_max_left _ _)
  · push Not at hy
    have : 2 < ‖y‖ ^ 2 := by nlinarith
    rw [fderiv_T₁_of_gt this]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)

/-- `T₁ - id` is bounded. -/
theorem exists_bound_T₁_sub : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖T₁ y - y‖ ≤ B := by
  have hc : Continuous fun y => T₁ y - y := (contDiff_T₁ (n := 0)).continuous.sub continuous_id
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 2
  · exact (hB₀ y (mem_closedBall_zero_iff.2 hy)).trans (le_max_left _ _)
  · push Not at hy
    have : 2 ≤ ‖y‖ ^ 2 := by nlinarith
    rw [T₁_eq_self this, sub_self, norm_zero]
    exact le_max_right _ _

/-- The truncation at scale `ε`: `T ε y = ε T₁(y/ε)`. -/
noncomputable def T (ε : ℝ) (y : ℂ) : ℂ := ε • T₁ (ε⁻¹ • y)

theorem contDiff_T (ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (T ε) := by
  unfold T
  exact (contDiff_T₁.comp (contDiff_id.const_smul ε⁻¹)).const_smul ε

theorem hasFDerivAt_T {ε : ℝ} (hε : 0 < ε) (y : ℂ) :
    HasFDerivAt (T ε) (fderiv ℝ T₁ (ε⁻¹ • y)) y := by
  have h1 : HasFDerivAt (fun y : ℂ => ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).const_smul ε⁻¹
  have h2 := ((contDiff_T₁ (n := 1)).differentiable one_ne_zero (ε⁻¹ • y)).hasFDerivAt.comp y h1
  have h3 : HasFDerivAt (T ε)
      (ε • (fderiv ℝ T₁ (ε⁻¹ • y)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) y :=
    h2.const_smul ε
  convert h3 using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

theorem fderiv_T {ε : ℝ} (hε : 0 < ε) (y : ℂ) : fderiv ℝ (T ε) y = fderiv ℝ T₁ (ε⁻¹ • y) :=
  (hasFDerivAt_T hε y).fderiv

theorem norm_inv_smul {ε : ℝ} (hε : 0 < ε) (y : ℂ) : ‖ε⁻¹ • y‖ = ‖y‖ / ε := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_eq_div]

theorem T_eq_zero {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : ‖y‖ ≤ ε) : T ε y = 0 := by
  rw [T, T₁_eq_zero, smul_zero]
  rw [norm_inv_smul hε, div_le_one hε]
  exact hy

theorem fderiv_T_of_lt {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : ‖y‖ < ε) : fderiv ℝ (T ε) y = 0 := by
  rw [fderiv_T hε, fderiv_T₁_of_lt]
  rw [norm_inv_smul hε, div_lt_one hε]
  exact hy

theorem fderiv_T_of_gt {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : 2 * ε ^ 2 < ‖y‖ ^ 2) :
    fderiv ℝ (T ε) y = ContinuousLinearMap.id ℝ ℂ := by
  rw [fderiv_T hε, fderiv_T₁_of_gt]
  rw [norm_inv_smul hε, div_pow, lt_div_iff₀ (by positivity)]
  exact hy

theorem norm_T_sub_le {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : ∀ y, ‖T₁ y - y‖ ≤ B) (y : ℂ) :
    ‖T ε y - y‖ ≤ ε * B := by
  have : T ε y - y = ε • (T₁ (ε⁻¹ • y) - ε⁻¹ • y) := by
    rw [T, smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (hB _) hε.le

end Thurston.Truncation
