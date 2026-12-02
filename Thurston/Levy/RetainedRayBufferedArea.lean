module

public import Thurston.Levy.RetainedStableRayChart

@[expose] public section

/-! # Area on the common comparison disc of the retained marked ray -/

open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The smaller raw base disc already has definite area, so the
larger disc used for the inverse sheets also retains that same area. -/
theorem RetainedStableRayChart.base_area_real_on_buffered_disc
    {X Y : ℝ → Type*} [∀ s, TopologicalSpace (X s)] [∀ s, ChartedSpace ℂ (X s)]
    [∀ s, IsManifold 𝓘(ℂ) ω (X s)] [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace ℂ (Y s)]
    [∀ s, IsManifold 𝓘(ℂ) ω (Y s)] [∀ s, MeasurableSpace (X s)] [∀ s, MeasurableSpace (Y s)]
    {V : ∀ s, Set (Y s)} {p : ∀ s, Y s → X s}
    {μ : ∀ s, Measure (X s)} {ν : ∀ s, Measure (Y s)}
    (R : RetainedStableRayChart V p μ ν) (hfin : ∀ n, μ (R.time n) univ ≠ ⊤) :
    letI := R.topo
    letI := R.charts
    let c := chartAt ℂ R.b R.b
    let r := R.placements.radius R.b
    ∀ n, R.baseMass ≤ (μ (R.time n)).real (R.placements.chart n R.b '' ball c (7 * r / 8)) := by
  intro c r n
  let := R.topo
  let := R.charts
  have hr : 0 < r := R.placements.radius_pos R.b
  let U := R.placements.chart n R.b '' ball c (7 * r / 8)
  have hU : μ (R.time n) U ≠ ⊤ := ne_top_of_le_ne_top (hfin n) (measure_mono (subset_univ _))
  have hA : ENNReal.ofReal R.baseMass ≤ μ (R.time n) U :=
    (R.baseArea_lower n).trans (measure_mono (image_mono (ball_subset_ball (by linarith))))
  have h := ENNReal.toReal_mono hU hA
  rw [ENNReal.toReal_ofReal R.baseMass_pos.le] at h
  exact h

end Thurston
