module

public import Thurston.Levy.CollarSurfaceArea
public import Thurston.Levy.CollarEndCoefficient
public import Thurston.Analysis.BranchNormal

@[expose] public section

/-! # Collar coefficients from the actual extended conformal charts -/

open Set Metric Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- An actual round collar extending beyond its two boundary circles
gives the holomorphic logarithmic coefficient, and the relative buffers
give a common pointwise end bound from unit flat area. -/
theorem exists_logarithmic_coeff_of_buffered_collar
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hq₁ : quadDiffNorm q ≤ 1)
    (E : ConfAnnulus Y) {L : ℝ} (hL : 0 < L)
    (hcl : closedBall (0 : ℂ) (Real.exp L) \ ball 0 1 ⊆ E.dom)
    {η : ℝ} (hη : 0 < η)
    (hbuf : ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp L → closedBall z (η * ‖z‖) ⊆ E.dom) :
    ∃ (B : ConfAnnulus Y) (Φ : ℂ → ℂ),
      B.e = E.e ∧ B.dom = annulus 1 (Real.exp L) ∧
      (∀ z ∈ B.dom, pbQD q B.e z z = Φ z / z ^ 2) ∧
      Measurable Φ ∧ ContinuousOn Φ (closedBall 0 (Real.exp L) \ ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) (Real.exp L) \ closedBall 0 1, DifferentiableAt ℂ Φ z) ∧
      ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp L → ‖Φ z‖ ≤ (Real.pi * η ^ 2)⁻¹ := by
  classical
  let A : Set ℂ := annulus 1 (Real.exp L)
  have hsub : A ⊆ E.dom := fun _ hz => hcl
    ⟨mem_closedBall_zero_iff.2 hz.2.le, fun h => not_lt_of_ge (mem_ball_zero_iff.1 h).le hz.1⟩
  let B : ConfAnnulus Y := ⟨1, Real.exp L, one_pos, Real.one_lt_exp_iff.2 hL, E.e,
    E.inj.mono hsub, fun z hz => E.holo z (hsub hz)⟩
  let F (z : ℂ) := pbQD q E.e z z
  have hEo : IsOpen E.dom := isOpen_annulus _ _
  have hF : DifferentiableOn ℂ F E.dom := differentiableOn_pbQD_diagonal hq hEo E.holo
  have harea : (∫⁻ w in E.dom, ‖F w‖ₑ) ≤ 1 := by
    have h := (quadAreaMeasure_image_eq_lintegral_pbQD hq hEo E.holo E.inj hEo.measurableSet subset_rfl).2
    rw [show (∫⁻ w in E.dom, ‖F w‖ₑ) = quadAreaMeasure q (E.e '' E.dom) by
      simpa only [F, ofReal_norm] using h.symm]
    exact (measure_mono (subset_univ _)).trans ((quadAreaMeasure_univ hq).trans_le hq₁)
  let Φ := E.dom.piecewise (fun z => z ^ 2 * F z) (fun _ => (0 : ℂ))
  have hΦ z (hz : z ∈ E.dom) : Φ z = z ^ 2 * F z := piecewise_eq_of_mem _ _ _ hz
  have hΦc : ContinuousOn (fun z => z ^ 2 * F z) E.dom := (continuous_id.pow 2).continuousOn.mul hF.continuousOn
  refine ⟨B, Φ, rfl, rfl, ?_, hΦc.measurable_piecewise continuousOn_const hEo.measurableSet, ?_, ?_, ?_⟩
  · intro z hz
    change F z = Φ z / z ^ 2
    rw [hΦ z (hsub hz)]
    have hz₀ : z ≠ 0 := by
      rintro rfl
      have h : (1 : ℝ) < ‖(0 : ℂ)‖ := hz.1
      norm_num at h
    field_simp
  · exact (hΦc.mono hcl).congr (fun z hz => hΦ z (hcl hz))
  · intro z hz
    have hz' := hsub (show z ∈ A from
      ⟨lt_of_not_ge fun h => hz.2 (mem_closedBall_zero_iff.2 h), mem_ball_zero_iff.1 hz.1⟩)
    refine ((differentiableAt_pow 2).mul (hF.differentiableAt (hEo.mem_nhds hz'))).congr_of_eventuallyEq ?_
    filter_upwards [hEo.mem_nhds hz'] with w hw
    exact hΦ w hw
  · intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      rcases hz with hz | hz
      · norm_num at hz
      · exact (Real.exp_pos L).ne' (by simpa using hz.symm)
    have hE : z ∈ E.dom := hbuf z hz (mem_closedBall_self (mul_nonneg hη.le (norm_nonneg _)))
    rw [hΦ z hE]
    exact norm_logarithmic_coeff_le_of_relative_buffer hEo hF harea hz₀ hη (hbuf z hz)

end Thurston
