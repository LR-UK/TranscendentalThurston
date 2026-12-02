module

public import Thurston.Analysis.PulledTransverseDensity
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Stability of transverse speed under chart approximation -/

open Complex

namespace Thurston

/-- The transverse speed is independent of the choice of square root. -/
noncomputable def transverseSpeed (q v : ℂ) : ℝ :=
  Real.sqrt (transverseAbsSq q v)

theorem transverseSpeed_of_sq (a v : ℂ) :
    transverseSpeed (a ^ 2) v = |(a * v).re| := by
  rw [transverseSpeed, transverseAbsSq_of_sq, Real.sqrt_sq_eq_abs, transverseCovector_apply]

theorem transverseSpeed_nonneg (q v : ℂ) : 0 ≤ transverseSpeed q v :=
  Real.sqrt_nonneg _

/-- At fixed coefficient the transverse speed is Lipschitz in velocity. -/
theorem abs_transverseSpeed_sub_velocity_le (q v w : ℂ) :
    |transverseSpeed q v - transverseSpeed q w| ≤ Real.sqrt ‖q‖ * ‖v - w‖ := by
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < (2 : ℕ))
  rw [transverseSpeed_of_sq, transverseSpeed_of_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ |(a * v).re - (a * w).re| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(a * (v - w)).re| := by rw [mul_sub, Complex.sub_re]
    _ ≤ ‖a * (v - w)‖ := Complex.abs_re_le_norm _
    _ = _ := norm_mul _ _

private theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  wlog hxy : y ≤ x generalizing x y with h
  · rw [abs_sub_comm (Real.sqrt x), abs_sub_comm x]
    exact h hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
  apply (sq_le_sq₀ (sub_nonneg.2 (Real.sqrt_le_sqrt hxy)) (Real.sqrt_nonneg _)).1
  have hM : 0 ≤ Real.sqrt y * (Real.sqrt x - Real.sqrt y) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 (Real.sqrt_le_sqrt hxy))
  rw [Real.sq_sqrt (sub_nonneg.2 hxy)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- At fixed velocity the transverse speed has a square-root modulus
of continuity in the quadratic coefficient. -/
theorem abs_transverseSpeed_sub_coefficient_le (q r v : ℂ) :
    |transverseSpeed q v - transverseSpeed r v| ≤ Real.sqrt ‖q - r‖ * ‖v‖ := by
  have hQ (z w : ℂ) : |((‖z‖ + z.re) - (‖w‖ + w.re)) / 2| ≤ ‖z - w‖ := by
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_le_iff₀ (by norm_num : 0 < (2 : ℝ))]
    have hE : ‖z‖ + z.re - (‖w‖ + w.re) = (‖z‖ - ‖w‖) + (z - w).re := by
      rw [Complex.sub_re]
      ring
    rw [hE]
    exact (abs_add_le ..).trans (by
      linarith [abs_norm_sub_norm_le z w, Complex.abs_re_le_norm (z - w)])
  have hAbs : |transverseAbsSq q v - transverseAbsSq r v| ≤ ‖q - r‖ * ‖v‖ ^ 2 := by
    unfold transverseAbsSq
    rw [← sub_div]
    calc
      _ ≤ ‖q * v ^ 2 - r * v ^ 2‖ := hQ (q * v ^ 2) (r * v ^ 2)
      _ = _ := by rw [← sub_mul, norm_mul, norm_pow]
  calc
    _ ≤ Real.sqrt |transverseAbsSq q v - transverseAbsSq r v| :=
      abs_sqrt_sub_sqrt_le_sqrt_abs_sub (transverseAbsSq_nonneg _ _) (transverseAbsSq_nonneg _ _)
    _ ≤ Real.sqrt (‖q - r‖ * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hAbs
    _ = _ := by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end Thurston
