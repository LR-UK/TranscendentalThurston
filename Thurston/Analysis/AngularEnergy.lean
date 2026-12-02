module

public import Thurston.Analysis.AngularChartDefect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # Converting the unused covector area into the integrated angular bound -/

open Filter MeasureTheory

noncomputable section

namespace Thurston

/-- Projection along a quadratic direction has magnitude at most the
absolute quadratic coefficient, including at a zero of the direction. -/
theorem abs_quadraticProjection_le_norm (q r : ℂ) : |quadraticProjection q r| ≤ ‖r‖ := by
  unfold quadraticProjection
  calc
    _ ≤ ‖(star q / (‖q‖ : ℂ)) * r‖ := Complex.abs_re_le_norm _
    _ ≤ ‖r‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_quadraticProjection_factor_le_one q)

/-- The angular factor for a regular point is at least the common factor
used for both the regular and exterior areas. -/
theorem one_sub_exp_two_le_one_sub_exp_four {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-(2 * u)) ≤ 1 - Real.exp (-(4 * u)) := by
  have h := Real.exp_le_exp.2 (show -(4 * u) ≤ -(2 * u) by linarith)
  linarith

/-- Integrating the uniform pointwise angle-exterior defect bound gives the
manuscript's estimate in terms of the difference of the rescaled energies. -/
theorem integral_angular_mass_le_of_unused_area {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g b d : X → ℝ} (hg : Integrable g μ) (hb : Integrable (fun x => b x ^ 2) μ)
    (hd : Integrable d μ) {c Es Et u : ℝ}
    (hu : 0 < u) (hEt : (∫ x, g x ∂μ) = Et) (hEs : Es ≤ c * ∫ x, b x ^ 2 ∂μ)
    (hdef : ∀ᵐ x ∂μ, ((1 - Real.exp (-(2 * u))) / 2) * d x ≤ g x - c * b x ^ 2) :
    ∫ x, d x ∂μ ≤ 2 / (1 - Real.exp (-(2 * u))) * (Et - Es) := by
  let k := (1 - Real.exp (-(2 * u))) / 2
  have hk : 0 < k := by
    have h := Real.exp_lt_one_iff.2 (show -(2 * u) < 0 by linarith)
    dsimp [k]
    linarith
  have hi := integral_mono_ae (hd.const_mul k) (hg.sub (hb.const_mul c)) hdef
  simp only [Pi.sub_apply] at hi
  rw [integral_const_mul, integral_sub hg (hb.const_mul c), integral_const_mul, hEt] at hi
  have hh : k * (∫ x, d x ∂μ) ≤ Et - Es := hi.trans (sub_le_sub_left hEs _)
  have hki : k⁻¹ = 2 / (1 - Real.exp (-(2 * u))) := by
    dsimp [k]
    rw [inv_div]
  rw [← hki]
  exact (le_inv_mul_iff₀ hk).2 hh

end Thurston
