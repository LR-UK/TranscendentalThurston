module

public import Thurston.Analysis.TransportedQuadraticArea
public import Thurston.Analysis.ReferenceTransverseDensity
public import Thurston.Cylinder.AuxDensity

@[expose] public section

/-! # Area transport on measurable subsets of the marked surfaces -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]

/-- The part of each chart piece lying in a measurable surface subset has a
measurable chart image. -/
theorem measurableSet_chartPiece_inter {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    {W : Set X} (hW : MeasurableSet W) (i : ℕ) :
    MeasurableSet (chartAt ℂ (x i) '' (P i ∩ W)) := by
  classical
  let e := chartAt ℂ (x i)
  let A := e '' P i
  let F := A.piecewise e.symm (fun _ => x i)
  have hA : MeasurableSet A := (hP.1 i).2
  have hAt : A ⊆ e.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact e.map_source ((hP.1 i).1 hu)
  have hFm : Measurable F :=
    (e.continuousOn_symm.mono hAt).measurable_piecewise continuousOn_const hA
  have h : e '' (P i ∩ W) = F ⁻¹' W ∩ A := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu, hW'⟩, rfl⟩
      have hmem : e u ∈ A := mem_image_of_mem _ hu
      refine ⟨?_, hmem⟩
      change F (e u) ∈ W
      dsimp only [F]
      rw [Set.piecewise_eq_of_mem _ _ _ hmem, e.left_inv ((hP.1 i).1 hu)]
      exact hW'
    · rintro ⟨hz, u, hu, rfl⟩
      change F (e u) ∈ W at hz
      dsimp only [F] at hz
      rw [Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem e hu), e.left_inv ((hP.1 i).1 hu)] at hz
      exact ⟨u, ⟨hu, hz⟩, rfl⟩
  rw [h]
  exact (hFm hW).inter hA

/-- The disjoint coordinate representation of a measurable surface region. -/
def chartPartitionRegion (x : ℕ → X) (P : ℕ → Set X) (W : Set X) : Set (ℕ × ℂ) :=
  {p | p.2 ∈ chartAt ℂ (x p.1) '' (P p.1 ∩ W)}

/-- Restricting the disjoint chart measure to a surface region amounts to
intersecting every chart piece with the region. -/
theorem lintegral_chartPartitionRegion {x : ℕ → X} {P : ℕ → Set X}
    (hP : IsChartPartition X x P) {W : Set X} (hW : MeasurableSet W)
    {g : ℕ × ℂ → ℝ≥0∞} (hg : Measurable g) :
    MeasurableSet (chartPartitionRegion x P W) ∧
      (∫⁻ p in chartPartitionRegion x P W, g p ∂chartPartitionMeasure x P) =
        ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ W), g (i, z) := by
  let U := chartPartitionRegion x P W
  have hUM : MeasurableSet U := by
    have h : U = ⋃ i, ({i} : Set ℕ) ×ˢ (chartAt ℂ (x i) '' (P i ∩ W)) := by
      ext p
      simp [U, chartPartitionRegion]
    rw [h]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod
      (measurableSet_chartPiece_inter hP hW i)
  refine ⟨hUM, ?_⟩
  rw [← lintegral_indicator hUM, lintegral_chartPartitionMeasure x P (hg.indicator hUM)]
  refine tsum_congr fun i => ?_
  let A := chartAt ℂ (x i) '' (P i ∩ W)
  have hA : MeasurableSet A := measurableSet_chartPiece_inter hP hW i
  have hAx : A ⊆ chartAt ℂ (x i) '' P i := image_mono inter_subset_left
  have he : (fun z => U.indicator g (i, z)) = A.indicator (fun z => g (i, z)) := by
    funext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem (show (i, z) ∈ U from hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (show (i, z) ∉ U from hz), indicator_of_notMem hz]
  rw [he, lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.2 hAx]

variable [IsManifold 𝓘(ℂ) ω X]

/-- The flat quadratic area on any measurable region is the integral of the
absolute quadratic coefficient on the chart pieces in that region. -/
theorem chartDensityMeasure_transverse_id_apply {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) {W : Set X} (hW : MeasurableSet W) :
    chartDensityMeasure (transversePullbackDensity q id) x P W =
      ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ W), ENNReal.ofReal ‖q (x i) z‖ := by
  rw [chartDensityMeasure_apply _ hP hW]
  refine tsum_congr fun i => setLIntegral_congr_fun (measurableSet_chartPiece_inter hP hW i) ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [transversePullbackDensity_id hq _ ((chartAt ℂ (x i)).map_source ((hP.1 i).1 hy.1)),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

end Thurston
