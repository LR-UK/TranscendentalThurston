module

public import Thurston.Analysis.UniformMeasureLimit

@[expose] public section

/-! # The fixed-source and projected limits of the rescaled ray area -/

open Set Function Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section
namespace Thurston

/-- The measure on the fixed base obtained from a regular-domain
restriction of the rescaled reference area. -/
def rayProjectedArea {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : X → Y) (V : Set X) (ν : Measure X) : Measure Y :=
  Measure.map G (ν.restrict V)


/-- For commuting markings the moving projected measure pulls back to
the projection of the regular-domain measure in the fixed marking. -/
theorem map_projectedArea_eq_fixed_regular_marking
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    [BorelSpace X] [BorelSpace Y] [BorelSpace X'] [BorelSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') (μ : Measure X')
    {G : X → Y} (hG : Measurable G) {G' : X' → Y'} (hG' : Measurable G')
    {V : Set X} {V' : Set X'} (hV : MeasurableSet V)
    (hVmap : V' = ψ '' V) (hcomm : ∀ x ∈ V, G' (ψ x) = φ (G x)) :
    Measure.map φ.symm (rayProjectedArea G' V' μ) =
      rayProjectedArea G V (Measure.map ψ.symm μ) := by
  ext B hB
  have hφB : MeasurableSet (φ.symm ⁻¹' B) := φ.symm.continuous.measurable hB
  rw [Measure.map_apply φ.symm.continuous.measurable hB,
    rayProjectedArea, Measure.map_apply hG' hφB, Measure.restrict_apply (hG' hφB),
    rayProjectedArea, Measure.map_apply hG hB, Measure.restrict_apply (hG hB),
    Measure.map_apply ψ.symm.continuous.measurable ((hG hB).inter hV)]
  congr 1
  ext x
  have hmem : x ∈ V' ↔ ψ.symm x ∈ V := by
    rw [hVmap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hy
    · intro hx
      exact ⟨ψ.symm x, hx, ψ.apply_symm_apply x⟩
  change (φ.symm (G' x) ∈ B ∧ x ∈ V') ↔ (G (ψ.symm x) ∈ B ∧ ψ.symm x ∈ V)
  rw [hmem]
  by_cases hx : ψ.symm x ∈ V
  · have he := hcomm (ψ.symm x) hx
    rw [ψ.apply_symm_apply] at he
    rw [he, φ.symm_apply_apply]
  · simp only [hx, and_false]
/-- The limiting projected measure is the pushforward of the limiting
source measure on the regular domain. If the lost exterior mass tends
to zero, it has the full limiting mass. -/
theorem exists_ray_projected_area_limit
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : ℝ → Measure X) [∀ t, IsFiniteMeasure (ν t)]
    {V : Set X} (hV : MeasurableSet V) {G : X → Y} (hG : Measurable G)
    {E : ℝ≥0∞}
    (hMass : Tendsto (fun t => ν t univ) atTop (𝓝 E))
    (hExterior : Tendsto (fun t => ν t Vᶜ) atTop (𝓝 0))
    (hVariation : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ t ≥ t₀,
      ∀ B : Set X, MeasurableSet B → ν t B ≤ ν s B + ε ∧ ν s B ≤ ν t B + ε)
    {ρ : Measure Y} (hAC : ∀ t, rayProjectedArea G V (ν t) ≪ ρ) :
    ∃ νLim : Measure X, IsFiniteMeasure νLim ∧ νLim Vᶜ = 0 ∧
      (∀ B : Set X, MeasurableSet B → Tendsto (fun t => ν t B) atTop (𝓝 (νLim B))) ∧
      let lam := rayProjectedArea G V νLim
      lam univ = E ∧ lam ≪ ρ ∧
      (∀ B : Set Y, MeasurableSet B →
        Tendsto (fun t => rayProjectedArea G V (ν t) B) atTop (𝓝 (lam B))) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B : Set Y, MeasurableSet B →
        lam B ≤ rayProjectedArea G V (ν t) B + ε ∧
        rayProjectedArea G V (ν t) B ≤ lam B + ε := by
  obtain ⟨νLim, hfin, hν, hUnif⟩ := exists_limit_measure_of_uniform_region_cauchy ν hVariation
  have hExterior₀ := tendsto_nhds_unique (hν Vᶜ hV.compl) hExterior
  have hM := tendsto_nhds_unique (hν univ MeasurableSet.univ) hMass
  have hVmass : νLim V = E := by
    have he : νLim V + νLim Vᶜ = νLim univ := by
      rw [← measure_union disjoint_compl_right hV.compl, union_compl_self]
    rwa [hExterior₀, add_zero, hM] at he
  have hApply (μ : Measure X) (B : Set Y) (hB : MeasurableSet B) :
      rayProjectedArea G V μ B = μ (G ⁻¹' B ∩ V) := by
    rw [rayProjectedArea, Measure.map_apply hG hB, Measure.restrict_apply (hG hB)]
  have hlam : ∀ B : Set Y, MeasurableSet B →
      Tendsto (fun t => rayProjectedArea G V (ν t) B) atTop (𝓝 (rayProjectedArea G V νLim B)) := by
    intro B hB
    simpa only [hApply _ B hB] using hν _ ((hG hB).inter hV)
  refine ⟨νLim, hfin, hExterior₀, hν, ?_, absolutelyContinuous_of_measure_region_limit _ hAC hlam,
    hlam, ?_⟩
  · simpa only [hApply νLim univ MeasurableSet.univ, preimage_univ, univ_inter] using hVmass
  · intro ε hε
    obtain ⟨t₀, ht₀⟩ := hUnif ε hε
    refine ⟨t₀, fun t ht B hB => ?_⟩
    simpa only [hApply _ B hB] using ht₀ t ht _ ((hG hB).inter hV)

end Thurston
