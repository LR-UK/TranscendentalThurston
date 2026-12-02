module

public import Thurston.Analysis.MarkedRayAreaLimit
public import Thurston.Analysis.QuadAreaScalar

@[expose] public section

/-! # The fixed-marking area is that of the rescaled differential -/

open Set Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- In the fixed marking the scalar can be put into the differential
before transporting its intrinsic area measure. -/
theorem rayReferenceArea_eq_map_rescaled_quadDiff
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ψ : X ≃ₜ Y) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (t : ℝ) :
    rayReferenceArea ψ r t =
      Measure.map ψ.symm (quadAreaMeasure ((Real.exp (2 * t) : ℂ) • r)) := by
  rw [rayReferenceArea, quadAreaMeasure_smul hr, Measure.map_smul _,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ψ.symm.continuous.measurable.aemeasurable

end Thurston