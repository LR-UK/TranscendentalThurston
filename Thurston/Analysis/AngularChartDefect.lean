module

public import Thurston.Analysis.TransverseDensityTarget
public import Thurston.Analysis.ProjectionChangeOfVariables
public import Thurston.Cylinder.EIdentity

@[expose] public section

/-! # Sharp angular area loss in arbitrary conformal charts -/

open Complex LiZhongQC

noncomputable section

namespace Thurston

/-- The natural stretch is the same real linear map used for the marked ray. -/
theorem rayStretchLinear_eq_unstretchCLM (u : ℝ) : rayStretchLinear u = unstretchCLM u := by
  ext z
  change (z.re • (Real.exp u : ℂ) + z.im • ((Real.exp (-u) : ℂ) * I)) = unstretch u z
  apply Complex.ext <;>
    simp only [unstretch_re, unstretch_im, add_re, add_im, smul_re, smul_im, smul_eq_mul,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, one_mul, mul_comm]

/-- The exterior defect is the factor `1 - e⁻²ᵘ` times transported area. -/
theorem transverse_defect_of_dzbar_eq_zero {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hc : dzbar g z = 0) (r : ℂ) (u : ℝ) :
    jacobian g z * ‖r‖ - Real.exp (-(2 * u)) * pulledTransverseDensitySq r (fderiv ℝ g z) =
      (1 - Real.exp (-(2 * u))) * (jacobian g z * ‖r‖) := by
  let D := fderiv ℝ g z
  have hD : D = ContinuousLinearMap.mul ℝ ℂ (D 1) := by
    ext w
    rw [ContinuousLinearMap.mul_apply']
    exact apply_eq_mul_of_complexAntilinearPart_eq_zero (complexAntilinearPart_eq_zero_of_dzbar hc) w
  have hd : jacobian g z = ‖D 1‖ ^ 2 := by
    rw [← det_fderiv_eq_jacobian hg]
    change LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = _
    conv_lhs => rw [hD]
    exact det_mulCLM _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < (2 : ℕ))
  rw [← ha, show fderiv ℝ g z = D from rfl, hd]
  have hscale : pulledTransverseDensitySq (a ^ 2) D = ‖a ^ 2‖ * ‖D 1‖ ^ 2 := by
    conv_lhs => rw [hD]
    exact pulledTransverseDensitySq_conformal _ _
  rw [hscale]
  ring

/-- Under a stretch expressed between two arbitrary conformal charts, the
unused pulled-back transverse area is proportional to the signed angular
defect of the target coefficient. -/
theorem transverse_defect_of_chartStretch {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) {u : ℝ} {c d q r : ℂ}
    (hD : fderiv ℝ g z =
      (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear u).comp (ContinuousLinearMap.mul ℝ ℂ c)))
    (hunit : q * d ^ 2 = 1) :
    jacobian g z * ‖r‖ - Real.exp (-(2 * u)) * pulledTransverseDensitySq r (fderiv ℝ g z) =
      ((1 - Real.exp (-(4 * u))) / 2) *
        (jacobian g z * (‖r‖ - quadraticProjection q r)) := by
  have hJ : jacobian g z = ‖d‖ ^ 2 * ‖c‖ ^ 2 := by
    rw [← det_fderiv_eq_jacobian hg, hD, rayStretchLinear_eq_unstretchCLM]
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, det_mulCLM, det_mulCLM, det_unstretchCLM, one_mul]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (r * d ^ 2) (by decide : 0 < (2 : ℕ))
  have hnorm : ‖a ^ 2‖ = ‖r‖ * ‖d‖ ^ 2 := by rw [ha, norm_mul, norm_pow]
  have hproj : (a ^ 2).re = ‖d‖ ^ 2 * quadraticProjection q r := by
    have h := quadraticProjection_mul q r (d ^ 2)
    rw [hunit, norm_pow] at h
    rw [ha, ← h]
    simp [quadraticProjection]
  have hscale : pulledTransverseDensitySq r (fderiv ℝ g z) =
      ‖(transverseCovector a).comp (rayStretchLinear u)‖ ^ 2 * ‖c‖ ^ 2 := by
    rw [hD, pulledTransverseDensitySq_mul_target, ← ha, pulledTransverseDensitySq_of_sq,
      ← ContinuousLinearMap.comp_assoc, norm_comp_complex_mul, mul_pow]
  have h := regular_transverse_area_defect a u
  rw [hnorm, hproj] at h
  rw [hJ, hscale]
  linear_combination (‖c‖ ^ 2) * h

end Thurston
