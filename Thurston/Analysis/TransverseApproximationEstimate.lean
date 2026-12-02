module

public import Thurston.Analysis.TransverseSpeedContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Transverse integrals of approximately equal chart paths -/

open Set Filter Topology MeasureTheory
open scoped Interval

namespace Thurston

/-- The speed of the zero velocity vanishes. -/
theorem transverseSpeed_zero_velocity (q : ℂ) : transverseSpeed q 0 = 0 := by
  simp [transverseSpeed, transverseAbsSq]

theorem transverseSpeed_le_sqrt_norm_mul (q v : ℂ) :
    transverseSpeed q v ≤ Real.sqrt ‖q‖ * ‖v‖ := by
  simpa only [transverseSpeed_zero_velocity, sub_zero, abs_of_nonneg (transverseSpeed_nonneg q v)] using
    abs_transverseSpeed_sub_velocity_le q v 0

theorem continuous_transverseSpeed :
    Continuous (fun p : ℂ × ℂ => transverseSpeed p.1 p.2) := by
  unfold transverseSpeed transverseAbsSq
  exact Real.continuous_sqrt.comp
    (((continuous_fst.mul (continuous_snd.pow 2)).norm.add
      (Complex.continuous_re.comp (continuous_fst.mul (continuous_snd.pow 2)))).div_const 2)

/-- A continuous bounded coefficient and integrable velocity have
integrable transverse speed. -/
theorem intervalIntegrable_transverseSpeed {q v : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hV : IntervalIntegrable v volume a b)
    (hM : ∀ x ∈ Icc a b, Real.sqrt ‖q x‖ ≤ M) :
    IntervalIntegrable (fun x => transverseSpeed (q x) (v x)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hqM : AEStronglyMeasurable q (volume.restrict (Ioc a b)) :=
    (hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hMeas := continuous_transverseSpeed.comp_aestronglyMeasurable
    (hqM.prodMk hV.1.aestronglyMeasurable)
  refine (hV.1.norm.const_mul M).mono' hMeas ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (transverseSpeed_nonneg _ _)]
  exact (transverseSpeed_le_sqrt_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hM x (Ioc_subset_Icc_self hx)) (norm_nonneg _))

/-- A uniform bound on the coefficient error and an L¹ bound on
the velocity error control the transverse integral. -/
theorem integral_transverseSpeed_le_add_error
    {q r v w : ℝ → ℂ} {a b M L : ℝ} (hab : a ≤ b)
    (hQ : ContinuousOn q (Icc a b)) (hR : ContinuousOn r (Icc a b))
    (hV : IntervalIntegrable v volume a b) (hW : IntervalIntegrable w volume a b)
    (hM : ∀ x ∈ Icc a b, Real.sqrt ‖q x‖ ≤ M)
    (hN : ∀ x ∈ Icc a b, Real.sqrt ‖r x‖ ≤ M)
    (hL : ∀ x ∈ Icc a b, Real.sqrt ‖q x - r x‖ ≤ L) :
    (∫ x in a..b, transverseSpeed (q x) (v x)) ≤
      (∫ x in a..b, transverseSpeed (r x) (w x)) +
        M * (∫ x in a..b, ‖v x - w x‖) + L * (∫ x in a..b, ‖w x‖) := by
  have hF := intervalIntegrable_transverseSpeed hab hQ hV hM
  have hG := intervalIntegrable_transverseSpeed hab hR hW hN
  have hDV := (hV.sub hW).norm.const_mul M
  have hDQ := hW.norm.const_mul L
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hG hDV, ← intervalIntegral.integral_add (hG.add hDV) hDQ]
  apply intervalIntegral.integral_mono_on hab hF ((hG.add hDV).add hDQ)
  intro x hx
  have hV' := le_trans (le_abs_self _) (abs_transverseSpeed_sub_velocity_le (q x) (v x) (w x))
  have hQ' := le_trans (le_abs_self _) (abs_transverseSpeed_sub_coefficient_le (q x) (r x) (w x))
  have hB := mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg (v x - w x))
  have hC := mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg (w x))
  linarith

end Thurston
