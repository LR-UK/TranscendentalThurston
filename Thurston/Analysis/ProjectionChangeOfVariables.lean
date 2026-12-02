module

public import Thurston.Cylinder.VIdentity
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # The angular projection gives a coordinate-independent signed area density -/

open Set MeasureTheory Complex

noncomputable section

namespace Thurston

/-- The component of a quadratic coefficient along the nonzero reference direction.
It is set to zero at a zero of the reference coefficient. -/
def quadraticProjection (q r : ℂ) : ℝ :=
  ((star q / (‖q‖ : ℂ)) * r).re

/-- The absolute normalising coefficient is bounded by one, including at zeros. -/
theorem norm_quadraticProjection_factor_le_one (q : ℂ) : ‖star q / (‖q‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]
  exact div_self_le_one (‖q‖)

/-- Scaling two quadratic coefficients by the same complex number scales their
real projection by its absolute value. -/
theorem quadraticProjection_mul (q r c : ℂ) :
    quadraticProjection (q * c) (r * c) = ‖c‖ * quadraticProjection q r := by
  by_cases hq : q = 0
  · simp [hq, quadraticProjection]
  by_cases hc : c = 0
  · simp [hc, quadraticProjection]
  have hqn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  have hsq : star c * c = ((‖c‖ : ℂ)) ^ 2 := by
    rw [mul_comm, star_def, mul_conj, normSq_eq_norm_sq]
    push_cast
    rfl
  unfold quadraticProjection
  rw [norm_mul, Complex.ofReal_mul, star_mul, ← Complex.re_ofReal_mul]
  congr 1
  field_simp [hcn, hqn]
  linear_combination (star q * r) * hsq

/-- The signed projection has the same holomorphic change of variables as area. -/
theorem setIntegral_quadraticProjection_pullback {U : Set ℂ} (hU : MeasurableSet U)
    {g : ℂ → ℂ} (hg : ∀ z ∈ U, DifferentiableAt ℂ g z) (hgi : InjOn g U)
    (q r : ℂ → ℂ) :
    (∫ z in U, quadraticProjection (q (g z) * deriv g z ^ 2) (r (g z) * deriv g z ^ 2)) =
      ∫ w in g '' U, quadraticProjection (q w) (r w) := by
  have hder z hz : HasFDerivWithinAt g (ContinuousLinearMap.mul ℝ ℂ (deriv g z)) U z :=
    ((hg z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_fderiv
      (by ext v; simp [mul_comm])
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hder hgi]
  refine setIntegral_congr_fun hU fun z hz => ?_
  rw [quadraticProjection_mul, norm_pow, smul_eq_mul]
  change ‖deriv g z‖ ^ 2 * quadraticProjection (q (g z)) (r (g z)) =
    |LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ (deriv g z)) : ℂ →ₗ[ℝ] ℂ)| *
      quadraticProjection (q (g z)) (r (g z))
  rw [det_mulCLM, abs_of_nonneg (sq_nonneg _)]

end Thurston
