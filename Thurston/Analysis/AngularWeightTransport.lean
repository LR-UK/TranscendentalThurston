module

public import Thurston.Analysis.QCAreaTransport
public import Thurston.Analysis.LiftedQuadraticPhase

@[expose] public section

/-! # Transporting real angular weights by the quasiconformal chart maps -/

open Set Filter Function MeasureTheory LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

/-- Quasiconformal area transport for an arbitrary measurable nonnegative
real weight, without a separate integrability assumption. -/
theorem setIntegral_image_eq_integral_qc_jacobian_nonneg {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsKQC f D K) {S : Set ℂ} (hS : MeasurableSet S) (hSD : S ⊆ D)
    {g : ℂ → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) :
    (∫ w in f '' S, g w) = ∫ z in S, jacobian f z * g (f z) := by
  classical
  let F := D.piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.2.2.1.1.measurable_piecewise continuousOn_const hf.1.measurableSet
  have hJ : Measurable (jacobian f) :=
    ((measurable_dz f).norm.pow_const 2).sub ((measurable_dzbar f).norm.pow_const 2)
  have heq : (fun z => jacobian f z * g (F z)) =ᵐ[volume.restrict S] fun z => jacobian f z * g (f z) := by
    filter_upwards [ae_restrict_mem hS] with z hz
    have hzF : F z = f z := piecewise_eq_of_mem _ _ _ (hSD hz)
    rw [hzF]
  have hj : ∀ᵐ z ∂volume.restrict S, 0 < jacobian f z := ae_mono (Measure.restrict_mono hSD le_rfl) (thm9_6_cor2_jacobian_pos hf)
  have hnonneg : 0 ≤ᵐ[volume.restrict S] fun z => jacobian f z * g (f z) :=
    hj.mono fun z hz => mul_nonneg hz.le (hg0 _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnonneg ((hJ.mul (hg.comp hFm)).aestronglyMeasurable.congr heq),
    lintegral_image_eq_lintegral_qc_jacobian hf hS hSD (fun w => ENNReal.ofReal (g w))]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hj] with z hz
  rw [ENNReal.ofReal_mul hz.le]

/-- The angular defect in one lifted chart equals the quadratic coefficient's
area density times the loss of phase. -/
theorem norm_mul_one_sub_quadraticPhase (Q R : ℂ) :
    ‖R‖ * (1 - quadraticPhase Q R) = ‖R‖ - quadraticProjection Q R := by
  by_cases h : R = 0
  · simp [h, quadraticProjection]
  · rw [mul_sub, mul_one, quadraticPhase, mul_div_assoc',
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h)]

end Thurston
