module

public import Thurston.Analysis.PushforwardProjection
public import Thurston.Analysis.BranchIntrinsicArea

@[expose] public section

/-! # Global angular loss bounds the loss on each actual inverse sheet -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- Angular loss on a buffered branch is nonnegative and bounded by
the total angular loss over the actual regular domain. The coefficient
direction is taken in the same placed chart as the branch. -/
theorem inverse_sheet_angular_defect_le_total
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [SecondCountableTopology X] [Nonempty X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {b : ℂ → Y} {e : ℂ → X} {D W : Set ℂ} (hD : IsOpen D)
    (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (he : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hbV : MapsTo b D V) (hbi : InjOn b D) (hproj : EqOn (G ∘ b) e D)
    (hΦm : Measurable (liftedQuadraticPhase q r G V)) :
    let F (z : ℂ) := ‖pbQD r b z z‖ - quadraticProjection (pbQD q e z z) (pbQD r b z z)
    let A := ∫ z in W, F z
    0 ≤ A ∧ A ≤ (quadDiffNorm r).toReal -
      ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  classical
  intro F A
  let Q (z : ℂ) := pbQD q e z z
  let R (z : ℂ) := pbQD r b z z
  let Φ := liftedQuadraticPhase q r G V
  let μ := quadAreaMeasure r
  letI : IsFiniteMeasure μ := ⟨by change quadAreaMeasure r univ < ⊤; rw [quadAreaMeasure_univ hr]; exact hrf.lt_top⟩
  have hΦi : Integrable Φ μ := integrable_liftedQuadraticPhase hr hrf hΦm
  have hΦle (y : Y) : Φ y ≤ 1 := by
    change liftedQuadraticPhase q r G V y ≤ 1
    by_cases hy : y ∈ V
    · rw [liftedQuadraticPhase, indicator_of_mem hy]
      exact (le_abs_self _).trans (abs_quadraticPhase_le_one _ _)
    · simp [Φ, liftedQuadraticPhase, hy]
  have hR : ContinuousOn R D := (differentiableOn_pbQD_diagonal hr hD hb).continuousOn
  have hQ : ContinuousOn Q D := (differentiableOn_pbQD_diagonal hq hD he).continuousOn
  obtain ⟨hBW, hArea⟩ := quadAreaMeasure_image_eq_lintegral_pbQD hr hD hb hbi hW hWD
  have hRI : IntegrableOn R W := by
    refine ⟨(hR.mono hWD).aestronglyMeasurable hW, hasFiniteIntegral_iff_eNorm.2 ?_⟩
    simp only [ofReal_norm] at hArea
    exact hArea ▸ measure_lt_top μ _
  have hPmeas : AEStronglyMeasurable (fun z => quadraticProjection (Q z) (R z)) (volume.restrict W) := by
    let Q' := D.piecewise Q (fun _ => 0)
    let R' := D.piecewise R (fun _ => 0)
    have hQ' : Measurable Q' := hQ.measurable_piecewise continuousOn_const hD.measurableSet
    have hR' : Measurable R' := hR.measurable_piecewise continuousOn_const hD.measurableSet
    have hm : Measurable (fun z => quadraticProjection (Q' z) (R' z)) := by
      unfold quadraticProjection
      fun_prop
    refine hm.aestronglyMeasurable.congr ((ae_restrict_mem hW).mono fun z hz => ?_)
    simp only [Q', R', piecewise_eq_of_mem _ _ _ (hWD hz)]
  have hPI : IntegrableOn (fun z => quadraticProjection (Q z) (R z)) W := by
    refine hRI.norm.mono' hPmeas ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_quadraticProjection_le_norm _ _
  obtain ⟨-, hInt⟩ := setIntegral_branchProjection_eq_intrinsic_of_parametrisation
    hq hr hD hW hWD hb hbV hG hproj hbi hΦm hΦi hPI
  have hNormA : (∫ z in W, ‖R z‖) = μ.real (b '' W) := by
    rw [integral_norm_eq_lintegral_eNorm hRI.aestronglyMeasurable,
      measureReal_def, show μ (b '' W) = ∫⁻ z in W, ‖R z‖ₑ by simpa only [ofReal_norm] using hArea]
  have hOne : Integrable (fun _ : Y => (1 : ℝ)) μ := integrable_const _
  have hEq : A = ∫ y in b '' W, (1 - Φ y) ∂μ := by
    change (∫ z in W, ‖R z‖ - quadraticProjection (Q z) (R z)) = _
    rw [integral_sub hRI.norm hPI, hNormA, hInt,
      integral_sub hOne.integrableOn hΦi.integrableOn]
    simp [integral_const, Measure.real, Φ, μ]
  have hIntAll : (∫ y, Φ y ∂μ) = ∫ y in V, Φ y ∂μ := by
    rw [← integral_indicator hV.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ V <;> simp [Φ, liftedQuadraticPhase, hy]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact setIntegral_nonneg hBW fun y _ => sub_nonneg.2 (hΦle y)
  · calc A = ∫ y in b '' W, (1 - Φ y) ∂μ := hEq
      _ ≤ ∫ y, (1 - Φ y) ∂μ := by
        simpa only [setIntegral_univ] using
          (setIntegral_mono_set (s := Set.image b W) (t := univ) (f := fun y => 1 - Φ y)
            (hOne.sub hΦi).integrableOn
            (Eventually.of_forall fun y => sub_nonneg.2 (hΦle y))
            (Eventually.of_forall fun _ _ => mem_univ _))
      _ = _ := by
        rw [integral_sub hOne hΦi, hIntAll, integral_const]
        simp [Measure.real, μ, Φ, quadAreaMeasure_univ hr]

end Thurston

