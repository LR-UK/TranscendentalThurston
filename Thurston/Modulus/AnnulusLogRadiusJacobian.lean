module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section

/-! # The Jacobian of the two logarithmic radii on an annulus overlap -/

open Set Filter Topology Complex Matrix
open scoped ContDiff InnerProduct

noncomputable section
namespace Thurston

/-- The two logarithmic radii, one in each annulus coordinate. -/
def logRadiusMap (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.log ‖z‖ : ℂ) + I * (Real.log ‖g z‖ : ℂ)

@[simp] theorem logRadiusMap_re (g : ℂ → ℂ) (z : ℂ) :
    (logRadiusMap g z).re = Real.log ‖z‖ := by simp [logRadiusMap, mul_re]

@[simp] theorem logRadiusMap_im (g : ℂ → ℂ) (z : ℂ) :
    (logRadiusMap g z).im = Real.log ‖g z‖ := by simp [logRadiusMap, mul_im]

private theorem contDiffAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℂ => Real.log ‖w‖) z :=
  (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)

theorem contDiffAt_logRadiusMap {g : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hg₀ : g z ≠ 0) (hg : AnalyticAt ℂ g z) :
    ContDiffAt ℝ 1 (logRadiusMap g) z := by
  have h₁ := ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_log_norm hz)
  have hga : AnalyticAt ℝ g z := hg.restrictScalars
  have hg' : ContDiffAt ℝ 1 g z := hga.contDiffAt
  have h₂ := ofRealCLM.contDiff.contDiffAt.comp z
    ((contDiffAt_log_norm hg₀).comp z hg')
  exact h₁.add (contDiffAt_const.mul h₂)

private theorem norm_fderiv_log_norm {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ => Real.log ‖w‖) z‖ = ‖z‖⁻¹ := by
  have h := (contDiffAt_norm ℝ (n := 1) hz).differentiableAt one_ne_zero
  rw [(h.hasFDerivAt.log (norm_ne_zero_iff.2 hz)).fderiv,
    norm_smul, norm_fderiv_norm h, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem norm_fderiv_log_norm_comp_le {g : ℂ → ℂ} {z : ℂ}
    (hg₀ : g z ≠ 0) (hg : DifferentiableAt ℂ g z) :
    ‖fderiv ℝ (fun w : ℂ => Real.log ‖g w‖) z‖ ≤ ‖deriv g z‖ / ‖g z‖ := by
  have he : fderiv ℝ g z = (fderiv ℂ g z).restrictScalars ℝ :=
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  change ‖fderiv ℝ ((fun w : ℂ => Real.log ‖w‖) ∘ g) z‖ ≤ _
  rw [fderiv_comp z ((contDiffAt_log_norm hg₀).differentiableAt one_ne_zero)
    (hg.restrictScalars ℝ)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by
    rw [norm_fderiv_log_norm hg₀, he, ContinuousLinearMap.norm_restrictScalars,
      ← norm_deriv_eq_norm_fderiv, div_eq_mul_inv, mul_comm])

private theorem normDet_le_mul_norm_components (L : ℂ →L[ℝ] ℂ) :
    L.normDet ≤ ‖reCLM.comp L‖ * ‖imCLM.comp L‖ := by
  let b := Complex.orthonormalBasisOneI
  have hrow (i : Fin 2) :
      (L†) (b i) = (((if i = 0 then reCLM else imCLM).comp L)†) (1 : ℝ) := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    rw [← b.repr_apply_apply]
    fin_cases i <;> simp [b, Complex.orthonormalBasisOneI_repr_apply]
  have hn (i : Fin 2) :
      ‖(L†) (b i)‖ ≤ ‖(if i = 0 then reCLM else imCLM).comp L‖ := by
    rw [hrow]
    exact (ContinuousLinearMap.le_opNorm _ (1 : ℝ)).trans_eq
      (by simp only [norm_one, mul_one, LinearIsometryEquiv.norm_map])
  have hdet : (L†).normDet = L.normDet := by
    change L.toLinearMap.adjoint.normDet = L.toLinearMap.normDet
    rw [L.toLinearMap.adjoint.normDet_eq_norm_det_toMatrix b b,
      L.toLinearMap.normDet_eq_norm_det_toMatrix b b, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, norm_star]
  have hcols (A : ℂ →L[ℝ] ℂ) : A.normDet ≤ ‖A 1‖ * ‖A I‖ := by
    change A.toLinearMap.normDet ≤ _
    rw [A.toLinearMap.normDet_eq_norm_det_toMatrix b b]
    have he : (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).det =
        (star (A 1) * A I).im := by
      simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, b,
        Complex.toBasis_orthonormalBasisOneI, Complex.coe_basisOneI_repr,
        Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
        ContinuousLinearMap.coe_coe, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [he, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  rw [← hdet]
  exact (hcols (L†)).trans (by
    simpa [b, Complex.coe_orthonormalBasisOneI] using
      mul_le_mul (hn 0) (hn 1) (norm_nonneg _) (norm_nonneg _))

/-- The absolute Jacobian is bounded by the product of the two logarithmic
radial densities. -/
theorem normDet_fderiv_logRadiusMap_le {g : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hg₀ : g z ≠ 0) (hg : AnalyticAt ℂ g z) :
    (fderiv ℝ (logRadiusMap g) z).normDet ≤ ‖z‖⁻¹ * (‖deriv g z‖ / ‖g z‖) := by
  let L := fderiv ℝ (logRadiusMap g) z
  have hd := (contDiffAt_logRadiusMap hz hg₀ hg).differentiableAt one_ne_zero
  have hre : reCLM.comp L = fderiv ℝ (fun w : ℂ => Real.log ‖w‖) z := by
    simpa only [Function.comp_def, reCLM_apply, logRadiusMap_re] using
      (reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm
  have him : imCLM.comp L = fderiv ℝ (fun w : ℂ => Real.log ‖g w‖) z := by
    simpa only [Function.comp_def, imCLM_apply, logRadiusMap_im] using
      (imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm
  refine (normDet_le_mul_norm_components L).trans ?_
  rw [hre, him, norm_fderiv_log_norm hz]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_log_norm_comp_le hg₀ hg.differentiableAt) (by positivity)

end Thurston
