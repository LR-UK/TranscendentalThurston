module

public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # The regular-coordinate angular defect in the two-time area estimate -/

open Complex

namespace Thurston

noncomputable section

/-- The real covector obtained by taking the real part of multiplication by a square root
coefficient of a quadratic differential. -/
def transverseCovector (a : ℂ) : ℂ →L[ℝ] ℝ :=
  a.re • reCLM - a.im • imCLM

theorem transverseCovector_apply (a z : ℂ) :
    transverseCovector a z = (a * z).re := by
  simp [transverseCovector, mul_re]

/-- The operator norm is the absolute value of the square root coefficient. -/
theorem norm_transverseCovector (a : ℂ) : ‖transverseCovector a‖ = ‖a‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [transverseCovector_apply, Real.norm_eq_abs, ← norm_mul]
    exact abs_re_le_norm _
  · by_cases ha : a = 0
    · simp [ha]
    have h := (transverseCovector a).le_opNorm (star a)
    rw [norm_star] at h
    rw [transverseCovector_apply, star_def, mul_conj, ofReal_re, Real.norm_eq_abs,
      abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq] at h
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) (norm_pos_iff.2 ha)

/-- The area-preserving linear part of the affine marking between two points on the ray. -/
def rayStretchLinear (u : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (Real.exp u : ℂ) + imCLM.smulRight ((Real.exp (-u) : ℂ) * I)

/-- Pulling back the transverse covector changes the real and imaginary coefficients by
the two reciprocal stretches. -/
theorem transverseCovector_comp_rayStretchLinear (a : ℂ) (u : ℝ) :
    (transverseCovector a).comp (rayStretchLinear u) =
      transverseCovector ⟨Real.exp u * a.re, Real.exp (-u) * a.im⟩ := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, transverseCovector_apply]
  change (a * (z.re • (Real.exp u : ℂ) + z.im • ((Real.exp (-u) : ℂ) * I))).re =
    ((⟨Real.exp u * a.re, Real.exp (-u) * a.im⟩ : ℂ) * z).re
  simp only [mul_re, mul_im, add_re, add_im, smul_re, smul_im, smul_eq_mul, ofReal_re, ofReal_im,
    I_re, I_im, mul_one, mul_zero, add_zero, sub_zero]
  ring

/-- On a regular natural coordinate the unused fraction of area, written without choosing
an argument of the quadratic differential coefficient. This also holds at a zero. -/
theorem regular_transverse_area_defect (a : ℂ) (u : ℝ) :
    ‖a ^ 2‖ - Real.exp (-(2 * u)) * ‖(transverseCovector a).comp (rayStretchLinear u)‖ ^ 2 =
      ((1 - Real.exp (-(4 * u))) / 2) * (‖a ^ 2‖ - (a ^ 2).re) := by
  rw [transverseCovector_comp_rayStretchLinear, norm_transverseCovector, norm_pow,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, pow_two a, mul_re, normSq_apply, normSq_apply]
  dsimp only
  have hh : Real.exp (-(2 * u)) * Real.exp u ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    simp
  have hv : Real.exp (-(2 * u)) * Real.exp (-u) ^ 2 = Real.exp (-(4 * u)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = a.im ^ 2 - Real.exp (-(4 * u)) * a.im ^ 2 := by
      linear_combination - (a.re ^ 2) * hh - (a.im ^ 2) * hv
    _ = _ := by ring

end

end Thurston

