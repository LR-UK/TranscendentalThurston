module

public import Thurston.Analysis.UniformMeasureLimit

@[expose] public section

/-! # Uniform comparison with a given pointwise measure limit -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Thurston

/-- Uniform two-time regional comparison passes to the given
pointwise limit with the same error and the same time threshold. -/
theorem eventually_uniform_region_comparison_to_limit
    {X : Type*} [MeasurableSpace X] (ν : ℝ → Measure X) (νLim : Measure X)
    (hLim : ∀ B : Set X, MeasurableSet B → Tendsto (fun t => ν t B) atTop (𝓝 (νLim B)))
    (hVar : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ t ≥ t₀,
      ∀ B : Set X, MeasurableSet B → ν t B ≤ ν s B + ε ∧ ν s B ≤ ν t B + ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B : Set X, MeasurableSet B →
      ν t B ≤ νLim B + ε ∧ νLim B ≤ ν t B + ε := by
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := hVar ε hε
  refine ⟨t₀, fun t ht B hB => ?_⟩
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hLim B hB).add tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop t₀] with s hs
    exact (ht₀ s hs t ht B hB).1
  · apply le_of_tendsto_of_tendsto (hLim B hB) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop t₀] with s hs
    exact (ht₀ s hs t ht B hB).2

end Thurston
