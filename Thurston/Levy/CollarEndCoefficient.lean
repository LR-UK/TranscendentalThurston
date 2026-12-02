module

public import Thurston.Levy.HolomorphicAreaCompactness

@[expose] public section

/-! # Uniform control of the quadratic coefficient at the ends of a collar -/

open Set Metric MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace Thurston

/-- A fixed relative buffer around a collar point gives a bound for the
coefficient in the logarithmic coordinate from unit total flat area. -/
theorem norm_logarithmic_coeff_le_of_relative_buffer {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (harea : (∫⁻ w in U, ‖F w‖ₑ) ≤ 1)
    {z : ℂ} (hz : z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hbuffer : closedBall z (η * ‖z‖) ⊆ U) :
    ‖z ^ 2 * F z‖ ≤ (Real.pi * η ^ 2)⁻¹ := by
  let r := η * ‖z‖
  have hr : 0 < r := mul_pos hη (norm_pos_iff.2 hz)
  have hFm : AEStronglyMeasurable F (volume.restrict U) :=
    hF.continuousOn.aestronglyMeasurable hU.measurableSet
  have hFi : Integrable F (volume.restrict U) :=
    ⟨hFm, hasFiniteIntegral_iff_eNorm.2 (harea.trans_lt ENNReal.one_lt_top)⟩
  have hV : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    exact mul_comm _ _
  have hmean := norm_le_setAverage_norm_ball hr
    (fun w hw => hF.analyticOnNhd hU w (hbuffer hw))
  rw [setAverage_eq, smul_eq_mul, hV] at hmean
  have hmass : (∫ w in ball z r, ‖F w‖) ≤ 1 := by
    calc
      _ ≤ ∫ w in U, ‖F w‖ :=
        setIntegral_mono_set hFi.norm (Eventually.of_forall fun w => norm_nonneg (F w))
          (Eventually.of_forall fun _ hw => hbuffer (ball_subset_closedBall hw))
      _ = (∫⁻ w in U, ‖F w‖ₑ).toReal := integral_norm_eq_lintegral_eNorm hFm
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using harea)
  have hbound : ‖F z‖ ≤ (Real.pi * r ^ 2)⁻¹ := by
    calc
      _ ≤ (Real.pi * r ^ 2)⁻¹ * (∫ w in ball z r, ‖F w‖) := hmean
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hmass
          (inv_nonneg.2 (mul_nonneg Real.pi_pos.le (sq_nonneg r)))
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg ‖z‖)).trans_eq ?_
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  dsimp [r]
  field_simp

end Thurston
