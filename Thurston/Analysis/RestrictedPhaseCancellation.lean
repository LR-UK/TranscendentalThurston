module

public import Thurston.Analysis.PushforwardCancellation

@[expose] public section

/-! # The phase may be restricted to the nonzero reference locus -/

open Set Filter Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Enlarging the regular domain by points where the reference
coefficient vanishes leaves its signed phase unchanged. -/
theorem liftedQuadraticPhase_eq_of_subset_of_zero_on_sdiff
    (q : X → ℂ → ℂ) (r : Y → ℂ → ℂ) (G : Y → X)
    {U V : Set Y} (hUV : U ⊆ V)
    (hzero : ∀ y ∈ V \ U, liftQD q G y (chartAt ℂ y y) = 0) :
    liftedQuadraticPhase q r G V = liftedQuadraticPhase q r G U := by
  ext y
  classical
  by_cases hy : y ∈ U
  · rw [liftedQuadraticPhase, liftedQuadraticPhase, indicator_of_mem (hUV hy), indicator_of_mem hy]
  · by_cases hv : y ∈ V
    · rw [liftedQuadraticPhase, indicator_of_mem hv, liftedQuadraticPhase, indicator_of_notMem hy,
        hzero y ⟨hv, hy⟩]
      simp [quadraticPhase, quadraticProjection]
    · rw [liftedQuadraticPhase, indicator_of_notMem hv, liftedQuadraticPhase, indicator_of_notMem hy]

/-- Cancellation for the full covering pushforward is controlled by
the angular loss computed on the smaller nonzero reference locus. -/
theorem area_loss_pushforward_le_restricted_phase_defect
    [SecondCountableTopology X] [Nonempty X]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤) {G : Y → X}
    {U V : Set Y} (hU : MeasurableSet U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hzero : ∀ y ∈ V \ U, liftQD q G y (chartAt ℂ y y) = 0)
    (hPhi : Measurable (liftedQuadraticPhase q r G U)) :
    (quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r G V)).toReal ≤
      (quadDiffNorm r).toReal - ∫ y in U, liftedQuadraticPhase q r G U y ∂quadAreaMeasure r := by
  let Φ := liftedQuadraticPhase q r G U
  have hEq := liftedQuadraticPhase_eq_of_subset_of_zero_on_sdiff q r G hUV hzero
  have hSmall : (∫ y in V, Φ y ∂quadAreaMeasure r) = ∫ y in U, Φ y ∂quadAreaMeasure r := by
    rw [← integral_indicator hV.measurableSet, ← integral_indicator hU]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ U
      · rw [indicator_of_mem (hUV hy), indicator_of_mem hy]
      · by_cases hv : y ∈ V
        · rw [indicator_of_mem hv, indicator_of_notMem hy]
          exact indicator_of_notMem hy _
        · rw [indicator_of_notMem hv, indicator_of_notMem hy]
  have h := area_loss_pushforward_le_defect_of_measurable_phase hq hr hrf hV hcov hG (hEq.symm ▸ hPhi)
  rwa [hEq, hSmall] at h

end Thurston

