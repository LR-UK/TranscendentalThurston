module

public import Thurston.Analysis.TransportedAreaMeasures
public import Thurston.Analysis.MarkedTwoTimeVariation

@[expose] public section

/-! # Uniform area comparison for regions chosen on either marked surface -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- An L¹ bound on a matched chart partition compares the two actual surface
area measures uniformly over all measurable regions. -/
theorem rescaled_quadAreas_le_add_of_integral_abs_sub
    {r : X → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqf : quadDiffNorm q ≠ ⊤)
    {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)))
    {cs ct : ℝ} (hcs : 0 ≤ cs) (hct : 0 ≤ ct) {δ : ℝ}
    (hδ : ∫ p, |ct * (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal -
      cs * (transversePullbackDensity r id (x p.1) p.2).toReal ^ 2| ∂chartPartitionMeasure x P ≤ δ) :
    let νs := ENNReal.ofReal cs • chartDensityMeasure (transversePullbackDensity r id) x P
    let νt := ENNReal.ofReal ct • Measure.map h.symm
      (chartDensityMeasure (transversePullbackDensity q id) (h ∘ x) (fun i => h '' P i))
    ∀ W : Set X, MeasurableSet W →
      νt W ≤ νs W + ENNReal.ofReal δ ∧ νs W ≤ νt W + ENNReal.ofReal δ := by
  intro νs νt W hW
  let f (p : ℕ × ℂ) := ct * (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal
  let g (p : ℕ × ℂ) := cs * (transversePullbackDensity r id (x p.1) p.2).toReal ^ 2
  let μ := chartPartitionMeasure x P
  let U := chartPartitionRegion x P W
  have hUm : MeasurableSet U := (lintegral_chartPartitionRegion hP hW (measurable_const (a := (0 : ℝ≥0∞)))).1
  have hρ := isDensityFamily_transversePullbackDensity hr continuous_id
  have hρfin : densityArea (transversePullbackDensity r id) ≠ ⊤ :=
    (densityArea_transversePullback_id hr hP).symm ▸ hrf
  have hρm : Measurable (fun p : ℕ × ℂ => transversePullbackDensity r id (x p.1) p.2) :=
    measurable_from_prod_countable_right fun i => hρ.1 (x i)
  have hgm : Measurable g :=
    measurable_const.mul ((ENNReal.measurable_toReal.comp hρm).pow_const 2)
  have hgi : Integrable g μ := ((integral_sq_chartPartitionMeasure_eq_densityArea
    hρ (transversePullbackDensity_ne_top r id) hρfin hP).1).const_mul cs
  obtain ⟨hfm', hfi', -, -⟩ := transportedQuadraticArea_chartPartition hq hqf hh hP hQ hdom
  have hfm : Measurable f := measurable_const.mul hfm'
  have hfi : Integrable f μ := hfi'.const_mul ct
  have hs : νs W = μ.withDensity (fun p => ENNReal.ofReal (g p)) U :=
    chartDensityMeasure_reference_eq_withDensity hr hP hW hcs
  have ht : νt W = μ.withDensity (fun p => ENNReal.ofReal (f p)) U :=
    chartDensityMeasure_target_eq_withDensity hq hh hP hQ hdom hW hct
  have hδ' : ∫ p, |g p - f p| ∂μ ≤ δ := by
    calc
      ∫ p, |g p - f p| ∂μ = ∫ p, |f p - g p| ∂μ := integral_congr_ae (Eventually.of_forall fun p => abs_sub_comm _ _)
      _ ≤ δ := hδ
  rw [hs, ht]
  exact ⟨withDensity_le_add_of_integral_abs_sub_le hfm hgm hfi hgi hδ hUm,
    withDensity_le_add_of_integral_abs_sub_le hgm hfm hgi hfi hδ' hUm⟩

end Thurston
