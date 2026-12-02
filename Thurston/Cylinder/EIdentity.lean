module

public import Thurston.Cylinder.VIdentity
public import Thurston.Teichmuller.PullbackExists
public import Thurston.Analysis.ConformalAE

@[expose] public section

/-! # The operator norm on the exterior `E` (ANSWER Q0004, step L4(d5))

On `E` the inverse marking is conformal almost everywhere (`ExteriorConformal`, in the weak sense
`IsConformalAEOnPlane`). For a quasiconformal local expression this is classical: almost every point
of `Ω ∩ E` is a point of real differentiability with `∂_{z̄} f = 0` (`IsConformalAEOnPlane.ae_dzbar`,
via weak = classical derivative `ae_eq_fderiv_of_isKQC`). There the derivative is multiplication by
`f_x`, so its operator norm is the conformal length factor `|f_x|`.

* `norm_fderiv_of_dzbar_eq_zero`, `ae_norm_fderiv_of_conformalAE`.
-/

open Set MeasureTheory Complex LiZhongQC

noncomputable section

namespace Thurston

/-- Where `∂_{z̄} f = 0`, the operator norm of the real derivative is the conformal factor. -/
theorem norm_fderiv_of_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (h : dzbar f z = 0) :
    ‖fderiv ℝ f z‖ = ‖fderiv ℝ f z 1‖ :=
  norm_eq_of_complexAntilinearPart_eq_zero (complexAntilinearPart_eq_zero_of_dzbar h)

/-- **The `E` identity.** For a quasiconformal map, conformal a.e. on `E`, almost every point of
`Ω ∩ E` is a point of differentiability where the operator norm is the conformal factor. -/
theorem ae_norm_fderiv_of_conformalAE {Ω E : Set ℂ} {f : ℂ → ℂ} {K : ℝ} (hf : IsKQC f Ω K)
    (h : IsConformalAEOnPlane Ω E f) :
    ∀ᵐ z ∂volume, z ∈ Ω ∩ E → DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z‖ = ‖fderiv ℝ f z 1‖ := by
  filter_upwards [h.ae_dzbar hf] with z hz hzE
  obtain ⟨hd, h0⟩ := hz hzE
  exact ⟨hd, norm_fderiv_of_dzbar_eq_zero h0⟩

/-- **The area factor on `E`**: where `f` is differentiable with `∂_{z̄} f = 0`, `‖Df‖² = det Df`. -/
theorem norm_sq_fderiv_of_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ f z)
    (h : dzbar f z = 0) :
    ‖fderiv ℝ f z‖ ^ 2 = LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) := by
  have hdz : dz f z = fderiv ℝ f z 1 := by
    have h' : (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 = 0 := h
    unfold dz
    linear_combination (-1 : ℂ) * h'
  rw [det_fderiv_eq_jacobian hd, jacobian, h, norm_zero, hdz, norm_fderiv_of_dzbar_eq_zero h]
  ring


/-- **The conformal length formula on `E`**: where `∂_{z̄} f = 0`, every direction is stretched by the
conformal factor, `|Df(z) c| = ‖Df(z)‖ |c|`. -/
theorem norm_fderiv_apply_of_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (h : dzbar f z = 0) (c : ℂ) :
    ‖fderiv ℝ f z c‖ = ‖fderiv ℝ f z‖ * ‖c‖ := by
  rw [apply_eq_mul_of_complexAntilinearPart_eq_zero (complexAntilinearPart_eq_zero_of_dzbar h),
    norm_mul, norm_fderiv_of_dzbar_eq_zero h]
end Thurston
