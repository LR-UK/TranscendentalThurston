module

public import Thurston.Analysis.ProjectedAreaContinuous

@[expose] public section

/-! # Absolute continuity after returning the projected measure to the fixed marking -/

open Set Topology Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Thurston

/-- If the ray marking preserves the reference area and the moving
projection is absolutely continuous, absolute continuity holds for the
projection of the rescaled measure in the original marking. -/
theorem rayProjectedArea_reference_absolutelyContinuous
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [Nonempty Y] [Nonempty Y']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    [BorelSpace X] [BorelSpace Y] [BorelSpace X'] [BorelSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') (μ : Measure X') (c : ℝ≥0∞)
    {G : X → Y} {G' : X' → Y'} {V : Set X} {V' : Set X'}
    (hV : MeasurableSet V) (hVmap : V' = ψ '' V)
    (hG : ContinuousOn G V) (hG' : ContinuousOn G' V')
    (hcomm : ∀ x ∈ V, G' (ψ x) = φ (G x))
    {ρ : Measure Y} {ρ' : Measure Y'}
    (hρ : Measure.map φ.symm ρ' = ρ)
    (hac : rayProjectedArea G' V' μ ≪ ρ') :
    rayProjectedArea G V (c • Measure.map ψ.symm μ) ≪ ρ := by
  have hV' : MeasurableSet V' := hVmap.symm ▸ ψ.measurableEmbedding.measurableSet_image.2 hV
  classical
  let J := V'.piecewise G' (fun _ => Classical.arbitrary Y')
  have hJ : Measurable J := hG'.measurable_piecewise continuousOn_const hV'
  have hm : AEMeasurable G' (μ.restrict V') :=
    hJ.aemeasurable.congr ((ae_restrict_mem hV').mono fun x hx => piecewise_eq_of_mem _ _ _ hx)
  have hScale : rayProjectedArea G' V' (c • μ) = c • rayProjectedArea G' V' μ := by
    rw [rayProjectedArea, Measure.restrict_smul, Measure.map_smul _ hm]
    rfl
  have hComp := map_projectedArea_eq_fixed_regular_marking_of_continuousOn ψ φ (c • μ)
    hV hVmap hG hG' hcomm
  rw [hScale, Measure.map_smul _ ψ.symm.continuous.measurable.aemeasurable] at hComp
  rw [← hComp, ← hρ]
  exact φ.symm.measurableEmbedding.absolutelyContinuous_map (hac.smul_left c)

end Thurston
