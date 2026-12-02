module

public import Thurston.Analysis.UniformRayVariation

@[expose] public section

/-! # A fixed compact part from the limiting area measure -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Thurston

/-- A finite inner-regular limiting measure supported in the regular
locus transfers tightness there to every sufficiently late measure
in a uniformly regionally convergent family. -/
theorem exists_fixed_compact_from_uniform_measure_limit
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ℝ → Measure X) (νLim : Measure X) [IsFiniteMeasure νLim]
    [νLim.InnerRegularCompactLTTop] {V : Set X} (hV : MeasurableSet V)
    (hExt : νLim Vᶜ = 0)
    (hUniform : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
      ν t B ≤ νLim B + ε) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, K ⊆ V ∧ IsCompact K ∧ ∃ t₀ : ℝ, ∀ t ≥ t₀, ν t Kᶜ ≤ ε := by
  have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hKV, hK, hKmass⟩ := hV.exists_isCompact_lt_add (measure_ne_top νLim V) hHalf.ne'
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hMass : νLim Set.univ = νLim V := by
    rw [← union_compl_self V, measure_union disjoint_compl_right hV.compl, hExt, add_zero]
  have hSmall : νLim Kᶜ ≤ ε / 2 := by
    rw [measure_compl hKm (measure_ne_top νLim K), tsub_le_iff_right, hMass, add_comm]
    exact hKmass.le
  obtain ⟨t₀, hLate⟩ := hUniform _ hHalf
  refine ⟨K, hKV, hK, t₀, fun t ht => ?_⟩
  calc
    ν t Kᶜ ≤ νLim Kᶜ + ε / 2 := hLate t ht Kᶜ hKm.compl
    _ ≤ ε / 2 + ε / 2 := add_le_add hSmall le_rfl
    _ = ε := ENNReal.add_halves ε

end Thurston

