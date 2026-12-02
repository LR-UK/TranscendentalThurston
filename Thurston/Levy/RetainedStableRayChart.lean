module

public import Thurston.Levy.ActualRetainedStableSheet

@[expose] public section

/-! # A retained base chart and actual deepest sheet on the marked ray -/

open Set Filter Function Metric Topology MeasureTheory
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

universe u v w

/-- The selected stable component, its normalized chart and its actual
deepest inverse sheet, with both areas retained along the same times. -/
structure RetainedStableRayChart
    {X : ℝ → Type v} {Y : ℝ → Type w}
    [∀ s, TopologicalSpace (X s)] [∀ s, ChartedSpace ℂ (X s)] [∀ s, IsManifold 𝓘(ℂ) ω (X s)]
    [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace ℂ (Y s)] [∀ s, IsManifold 𝓘(ℂ) ω (Y s)]
    [∀ s, MeasurableSpace (X s)] [∀ s, MeasurableSpace (Y s)]
    (regular : ∀ s, Set (Y s)) (p : ∀ s, Y s → X s)
    (baseArea : ∀ s, Measure (X s)) (sheetArea : ∀ s, Measure (Y s)) where
  time : ℕ → ℝ
  time_nonneg : ∀ n, 0 ≤ time n
  time_tendsto : Tendsto time atTop atTop
  B : Type u
  topo : TopologicalSpace B
  charts : letI := topo; ChartedSpace ℂ B
  complex : letI := topo; letI := charts; IsManifold 𝓘(ℂ) ω B
  hausdorff : letI := topo; T2Space B
  connected : letI := topo; PathConnectedSpace B
  secondCountable : letI := topo; SecondCountableTopology B
  b : B
  placements : letI := topo; letI := charts; StableConformalPlacements (X := fun n => X (time n)) b
  ends : letI := topo; letI := charts; letI := complex; PuncturedEndAtlas B
  collarGeometry : letI := topo; letI := charts; letI := complex; StableComponentEnds placements ends
  β : ∀ n, ℂ → Y (time n)
  baseMass : ℝ
  baseMass_pos : 0 < baseMass
  sheetMass : ℝ
  sheetMass_pos : 0 < sheetMass
  baseChart : letI := topo; letI := charts
    let c := chartAt ℂ b b
    let R := placements.radius b
    ∀ n, (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (placements.chart n b) z) ∧
      InjOn (placements.chart n b) (ball c R) ∧
      placements.chart n b c = placements.place n ⟨b, placements.base_mem n⟩
  sheetChart : letI := topo; letI := charts
    let c := chartAt ℂ b b
    let R := placements.radius b
    ∀ n, MapsTo (β n) (ball c R) (regular (time n)) ∧ InjOn (β n) (ball c R) ∧
      (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (β n) z) ∧
      EqOn (p (time n) ∘ β n) (placements.chart n b) (ball c R) ∧
      sheetMass ≤ (sheetArea (time n)).real (β n '' ball c (7 * R / 8))
  baseArea_lower : letI := topo; letI := charts
    let c := chartAt ℂ b b
    let R := placements.radius b
    ∀ n, ENNReal.ofReal baseMass ≤ baseArea (time n) (placements.chart n b '' ball c (3 * R / 4))

end Thurston

