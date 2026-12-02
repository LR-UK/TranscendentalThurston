module

public import Thurston.Levy.CollarArea

@[expose] public section

/-! # The normalized Laurent mode in a logarithmic collar -/

open Complex Set Metric MeasureTheory
open scoped Real ENNReal

noncomputable section

namespace Thurston

/-- The constant Laurent mode in a collar of length `L` is bounded by
the total area of its differential. In particular its mass stays in a
fixed compact interval when the surface has unit flat area. -/
theorem log_length_mul_norm_collar_mean_le_of_unit_area
    {Φ : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hm : Measurable Φ)
    (hc : ContinuousOn Φ (closedBall 0 (Real.exp L) \ ball 0 1))
    (hh : ∀ z ∈ ball (0 : ℂ) (Real.exp L) \ closedBall 0 1, DifferentiableAt ℂ Φ z)
    (harea : (∫⁻ z in LiZhongQC.annulus 1 (Real.exp L),
      ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤ 1) :
    L * ‖(2 * π * I)⁻¹ * ∮ z in C(0, Real.exp L), z⁻¹ * Φ z‖ ≤ (2 * π)⁻¹ := by
  let a := (2 * π * I)⁻¹ * ∮ z in C(0, Real.exp L), z⁻¹ * Φ z
  have h := (two_pi_log_mul_norm_mean_le_area one_pos (Real.one_lt_exp_iff.2 hL)
    hm hc hh).trans harea
  rw [div_one, Real.log_exp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one] at h
  have h' : (2 * π * ‖a‖) * L ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h
  calc
    L * ‖a‖ ≤ 1 / (2 * π) := (le_div_iff₀ Real.two_pi_pos).2 (by
      calc L * ‖a‖ * (2 * π) = (2 * π * ‖a‖) * L := by ring
        _ ≤ 1 := h')
    _ = (2 * π)⁻¹ := one_div _

end Thurston
