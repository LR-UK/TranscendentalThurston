module

public import Thurston.Analysis.MeasurableBranchArea
public import Thurston.Analysis.BranchProjectionMeasure

@[expose] public section

/-! # Positive quadratic area on the actual inverse-branch regions -/

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The surface area of a measurable region in an embedded holomorphic
coordinate is exactly the integrated absolute pullback coefficient. -/
theorem quadAreaMeasure_image_eq_lintegral_pbQD {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {b : ℂ → Y} {D W : Set ℂ} (hD : IsOpen D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) (hbi : InjOn b D)
    (hW : MeasurableSet W) (hWD : W ⊆ D) :
    MeasurableSet (b '' W) ∧
      quadAreaMeasure r (b '' W) = ∫⁻ z in W, ENNReal.ofReal ‖pbQD r b z z‖ := by
  obtain ⟨Q, y, hqd, -, hqs, hqm, hu, harea⟩ :=
    exists_chart_pieces_pullback_area_cover_on hr hD hb hbi hW hWD
  have hQm n : MeasurableSet (Q n) := measurableSet_of_measurable_chartImage (y n) (hqs n) (hqm n)
  refine ⟨hu ▸ MeasurableSet.iUnion hQm, ?_⟩
  rw [← hu, measure_iUnion hqd hQm, harea]
  exact tsum_congr fun n => quadAreaMeasure_apply_of_subset_chart hr (y n) (hQm n) (hqs n)

/-- On a chart of the regular base, an intrinsic flat-area null region
is also Lebesgue null in the chart. -/
theorem volume_chart_image_eq_zero_of_quadAreaMeasure_eq_zero
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (a : Y) {W : Set Y}
    (hW : MeasurableSet W) (hWa : W ⊆ (chartAt ℂ a).source)
    (hm : MeasurableSet (chartAt ℂ a '' W))
    (hreg : ∀ y ∈ W, IsRegularPoint q y)
    (hZ : quadAreaMeasure q W = 0) : volume (chartAt ℂ a '' W) = 0 := by
  have hqM : Measurable (fun z => ENNReal.ofReal ‖q a z‖) :=
    ENNReal.measurable_ofReal.comp (measurable_coeff_of_isHolQuadDiff hq a).norm
  rw [quadAreaMeasure_apply_of_subset_chart hq a hW hWa, setLIntegral_eq_zero_iff hm hqM] at hZ
  have h : ∀ᵐ z ∂volume, z ∉ chartAt ℂ a '' W := by
    filter_upwards [hZ] with z hz hzW
    obtain ⟨y, hy, rfl⟩ := hzW
    have hreg' : IsRegularPoint q ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
      rw [(chartAt ℂ a).left_inv (hWa hy)]
      exact hreg y hy
    have hne := (s26u_isRegularPoint_iff hq a ((chartAt ℂ a).map_source (hWa hy))).1 hreg'
    exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hne)).ne' (hz (mem_image_of_mem _ hy))
  rw [ae_iff] at h
  simpa only [not_not, ofPred_mem_eq] using h

end Thurston
