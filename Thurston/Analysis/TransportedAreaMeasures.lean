module

public import Thurston.Analysis.ChartRegionTransport
public import Thurston.Analysis.ComponentAC

@[expose] public section

/-! # The variation bound on measurable regions of the source surface -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The rescaled reference mass of a region is the chart integral of the
rescaled squared reference density on its coordinate representation. -/
theorem chartDensityMeasure_reference_eq_withDensity {r : X → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    {W : Set X} (hW : MeasurableSet W) {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.ofReal c • chartDensityMeasure (transversePullbackDensity r id) x P) W =
      (chartPartitionMeasure x P).withDensity
        (fun p => ENNReal.ofReal (c * (transversePullbackDensity r id (x p.1) p.2).toReal ^ 2))
        (chartPartitionRegion x P W) := by
  let ρ := transversePullbackDensity r id
  have hm : Measurable (fun p : ℕ × ℂ => ENNReal.ofReal c * ρ (x p.1) p.2 ^ 2) :=
    measurable_from_prod_countable_right fun i => measurable_const.mul
      (((isDensityFamily_transversePullbackDensity hr continuous_id).1 (x i)).pow_const 2)
  have hpoint (p : ℕ × ℂ) :
      ENNReal.ofReal (c * (ρ (x p.1) p.2).toReal ^ 2) = ENNReal.ofReal c * ρ (x p.1) p.2 ^ 2 := by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (transversePullbackDensity_ne_top r id _ _)]
  obtain ⟨hU, hI⟩ := lintegral_chartPartitionRegion hP hW hm
  change _ = (chartPartitionMeasure x P).withDensity
    (fun p => ENNReal.ofReal (c * (ρ (x p.1) p.2).toReal ^ 2)) (chartPartitionRegion x P W)
  rw [funext hpoint]
  rw [Measure.smul_apply, smul_eq_mul, chartDensityMeasure_apply _ hP hW,
    withDensity_apply _ hU, hI, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]

/-- The rescaled target mass of the corresponding region agrees exactly with
the rescaled quadratic area pulled through the Jacobian on the chart measure. -/
theorem chartDensityMeasure_target_eq_withDensity {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)))
    {W : Set X} (hW : MeasurableSet W) {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.ofReal c • Measure.map h.symm
      (chartDensityMeasure (transversePullbackDensity q id) (h ∘ x) (fun i => h '' P i))) W =
      (chartPartitionMeasure x P).withDensity
        (fun p => ENNReal.ofReal (c * (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal))
        (chartPartitionRegion x P W) := by
  let a (p : ℕ × ℂ) := transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2
  have hm : Measurable (fun p : ℕ × ℂ => ENNReal.ofReal c * a p) :=
    measurable_from_prod_countable_right fun i => measurable_const.mul
      (measurable_transportedQuadraticArea hq hh (x i) (h (x i)))
  have hpoint (p : ℕ × ℂ) : ENNReal.ofReal (c * (a p).toReal) = ENNReal.ofReal c * a p := by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (transportedQuadraticArea_ne_top q h _ _ _)]
  have hW' : MeasurableSet (h.symm ⁻¹' W) := h.symm.continuous.measurable hW
  have hW'' : h.symm ⁻¹' W = h '' W := by
    ext y
    constructor
    · exact fun hy => ⟨h.symm y, hy, h.apply_symm_apply y⟩
    · rintro ⟨v, hv, rfl⟩
      simpa only [mem_preimage, h.symm_apply_apply] using hv
  obtain ⟨hU, hI⟩ := lintegral_chartPartitionRegion hP hW hm
  change _ = (chartPartitionMeasure x P).withDensity
    (fun p => ENNReal.ofReal (c * (a p).toReal)) (chartPartitionRegion x P W)
  rw [funext hpoint]
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply h.symm.continuous.measurable hW,
    chartDensityMeasure_transverse_id_apply hq hQ hW', withDensity_apply _ hU, hI, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hsub : P i ∩ W ⊆ P i := inter_subset_left
  have hD : chartAt ℂ (x i) '' (P i ∩ W) ⊆ MS.pairDomain h (x i) (h (x i)) :=
    (image_mono hsub).trans (hdom i)
  have hEq : h '' P i ∩ h.symm ⁻¹' W = h '' (P i ∩ W) := by
    rw [hW'', image_inter h.injective]
  simp only [Function.comp_apply]
  rw [hEq, lintegral_qc_chartPiece_image hh (hsub.trans (hP.1 i).1)
    (measurableSet_chartPiece_inter hP hW i) hD, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  congr 1
  apply setLIntegral_congr_fun (measurableSet_chartPiece_inter hP hW i)
  intro z hz
  simp only [a, transportedQuadraticArea, indicator_of_mem (hD hz), Function.comp_apply]

end Thurston
