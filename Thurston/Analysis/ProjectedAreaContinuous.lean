module

public import Thurston.Analysis.RayProjectedLimitMeasure

@[expose] public section

/-! # Projected area for maps defined only on their regular domains -/

open Set Filter Function Topology MeasureTheory
noncomputable section

namespace Thurston

/-- The projection comparison uses continuity only where the original
partial maps are defined and holomorphic. -/
theorem map_projectedArea_eq_fixed_regular_marking_of_continuousOn
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [Nonempty Y] [Nonempty Y']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    [BorelSpace X] [BorelSpace Y] [BorelSpace X'] [BorelSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') (μ : Measure X')
    {G : X → Y} {G' : X' → Y'} {V : Set X} {V' : Set X'}
    (hV : MeasurableSet V) (hVmap : V' = ψ '' V)
    (hG : ContinuousOn G V) (hG' : ContinuousOn G' V')
    (hcomm : ∀ x ∈ V, G' (ψ x) = φ (G x)) :
    Measure.map φ.symm (rayProjectedArea G' V' μ) =
      rayProjectedArea G V (Measure.map ψ.symm μ) := by
  classical
  let J := V.piecewise G (fun _ => Classical.arbitrary Y)
  let J' := V'.piecewise G' (fun _ => Classical.arbitrary Y')
  have hV' : MeasurableSet V' := hVmap.symm ▸ ψ.measurableEmbedding.measurableSet_image.2 hV
  have hJ : Measurable J := hG.measurable_piecewise continuousOn_const hV
  have hJ' : Measurable J' := hG'.measurable_piecewise continuousOn_const hV'
  have hj (x : X) (hx : x ∈ V) : J x = G x := piecewise_eq_of_mem _ _ _ hx
  have hj' (x : X') (hx : x ∈ V') : J' x = G' x := piecewise_eq_of_mem _ _ _ hx
  have he (ν : Measure X) : rayProjectedArea J V ν = rayProjectedArea G V ν :=
    Measure.map_congr ((ae_restrict_mem hV).mono fun x hx => hj x hx)
  have he' : rayProjectedArea J' V' μ = rayProjectedArea G' V' μ :=
    Measure.map_congr ((ae_restrict_mem hV').mono fun x hx => hj' x hx)
  have hjComm (x : X) (hx : x ∈ V) : J' (ψ x) = φ (J x) := by
    rw [hj x hx, hj' _ (hVmap.symm ▸ mem_image_of_mem ψ hx)]
    exact hcomm x hx
  rw [← he', ← he]
  exact map_projectedArea_eq_fixed_regular_marking ψ φ μ hJ hJ' hV hVmap hjComm

end Thurston
