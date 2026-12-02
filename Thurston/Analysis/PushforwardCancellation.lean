module

public import Thurston.Analysis.PushforwardProjection

@[expose] public section

/-! # The intrinsic signed projection bounds cancellation in the actual pushforward -/

open Set Filter Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The sum of signed projections on a preferred chart partition is bounded
in absolute value by the area of the differential. -/
theorem abs_tsum_setIntegral_quadraticProjection_le_norm
    {q r : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) :
    |∑' i, ∫ z in chartAt ℂ (x i) '' P i, quadraticProjection (q (x i) z) (r (x i) z)| ≤
      (quadDiffNorm r).toReal := by
  let U (i : ℕ) := chartAt ℂ (x i) '' P i
  let A (i : ℕ) := ∫⁻ z in U i, ‖r (x i) z‖ₑ
  let B (i : ℕ) := ∫ z in U i, quadraticProjection (q (x i) z) (r (x i) z)
  have hsum : (∑' i, A i) = quadDiffNorm r := by
    have h := s26v_surfaceIntegral_eq_tsum hr (fun _ => 1) hP
    simpa only [quadDiffNorm, one_mul, ofReal_norm] using h.symm
  have hst : (∑' i, A i) ≠ ⊤ := hsum ▸ hrf
  have haf (i : ℕ) : A i ≠ ⊤ := ne_top_of_le_ne_top hst (le_tsum _ i)
  have hb (i : ℕ) : ‖B i‖ ≤ (A i).toReal := by
    have hqm := measurable_coeff_of_isHolQuadDiff hq (x i)
    have hrm := measurable_coeff_of_isHolQuadDiff hr (x i)
    have hcm : Measurable (fun z => quadraticProjection (q (x i) z) (r (x i) z)) := by
      unfold quadraticProjection
      exact Complex.continuous_re.measurable.comp
        (((continuous_star.measurable.comp hqm).div (Complex.continuous_ofReal.measurable.comp hqm.norm)).mul hrm)
    have hri : Integrable (r (x i)) (volume.restrict (U i)) :=
      ⟨hrm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 (haf i).lt_top⟩
    have hpi : Integrable (fun z => quadraticProjection (q (x i) z) (r (x i) z))
        (volume.restrict (U i)) := hri.norm.mono' hcm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact abs_quadraticProjection_le_norm _ _)
    have hc : (∫ z in U i, ‖r (x i) z‖) = (A i).toReal :=
      integral_norm_eq_lintegral_eNorm hrm.aestronglyMeasurable
    change ‖∫ z in U i, quadraticProjection (q (x i) z) (r (x i) z)‖ ≤ _
    rw [← hc]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hpi.norm hri.norm fun z => by
      rw [Real.norm_eq_abs]
      exact abs_quadraticProjection_le_norm _ _)
  have hReal : HasSum (fun i => (A i).toReal) (quadDiffNorm r).toReal := by
    convert (ENNReal.summable_toReal hst).hasSum using 1
    rw [← ENNReal.tsum_toReal_eq haf, hsum]
  simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hReal hb

variable [SecondCountableTopology X] [Nonempty X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The total cancellation in a covering pushforward is at most the angular
and exterior area loss for the given holomorphic direction. -/
theorem area_loss_pushforward_le_defect_of_measurable_phase {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hPhase : Measurable (liftedQuadraticPhase q r G V)) :
    (quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r G V)).toReal ≤
      (quadDiffNorm r).toReal - ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  obtain ⟨x, P, hP, h⟩ := exists_pushforward_projection_eq_of_measurable_phase hq hr hrf hV hcov hG hPhase
  have hfinite := ne_top_of_le_ne_top hrf (quadDiffNorm_pushforwardQD_le hr hrf hV hcov hG)
  have hnorm := abs_tsum_setIntegral_quadraticProjection_le_norm hq
    (isHolQuadDiff_pushforwardQD hr hrf hV hcov hG) hfinite hP
  rw [h] at hnorm
  exact sub_le_sub_left ((le_abs_self _).trans hnorm) _

/-- The cancellation estimate when the lifted reference
coefficient is nonzero on the covering domain. -/
theorem area_loss_pushforward_le_defect {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hQne : ∀ y ∈ V, liftQD q G y (chartAt ℂ y y) ≠ 0) :
    (quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r G V)).toReal ≤
      (quadDiffNorm r).toReal - ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r :=
  area_loss_pushforward_le_defect_of_measurable_phase hq hr hrf hV hcov hG
    (measurable_liftedQuadraticPhase hq hr hV hG hQne)

end Thurston
