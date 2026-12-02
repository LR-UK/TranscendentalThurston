module

public import Thurston.Analysis.TransverseAreaBound
public import Thurston.Analysis.ChartPartitionL2

@[expose] public section

/-! # Transported quadratic area on the source chart-partition measure -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- In a fixed chart pair this is the target quadratic area coefficient multiplied
by the Jacobian. The coefficient is set to zero outside the chart pair. -/
def transportedQuadraticArea (q : Y → ℂ → ℂ) (h : X → Y) (x : X) (y : Y) (z : ℂ) : ℝ≥0∞ :=
  (MS.pairDomain h x y).indicator
    (fun w => ENNReal.ofReal (jacobian (MS.pairExpr h x y) w) *
      ENNReal.ofReal ‖q y (MS.pairExpr h x y w)‖) z

theorem transportedQuadraticArea_ne_top (q : Y → ℂ → ℂ) (h : X → Y) (x : X) (y : Y) (z : ℂ) :
    transportedQuadraticArea q h x y z ≠ ⊤ := by
  by_cases hz : z ∈ MS.pairDomain h x y
  · rw [transportedQuadraticArea, indicator_of_mem hz]
    exact ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne ENNReal.ofReal_lt_top.ne
  · simp [transportedQuadraticArea, hz]

/-- Chart transport of the quadratic area defines a measurable coefficient. -/
theorem measurable_transportedQuadraticArea {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h) (x : X) (y : Y) :
    Measurable (transportedQuadraticArea q h x y) := by
  classical
  let V := MS.pairDomain h x y
  let g := MS.pairExpr h x y
  have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 x y
  have hg : Measurable (V.piecewise g (fun _ => 0)) :=
    hqc.2.2.1.1.measurable_piecewise continuousOn_const hqc.1.measurableSet
  have hJ : Measurable (jacobian g) :=
    ((measurable_dz g).norm.pow_const 2).sub ((measurable_dzbar g).norm.pow_const 2)
  have he : transportedQuadraticArea q h x y =
      V.indicator (fun z => ENNReal.ofReal (jacobian g z) *
        ENNReal.ofReal ‖q y (V.piecewise g (fun _ => 0) z)‖) := by
    funext z
    by_cases hz : z ∈ V
    · change V.indicator _ z = V.indicator _ z
      rw [indicator_of_mem hz, indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
    · change V.indicator _ z = V.indicator _ z
      rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [he]
  exact ((ENNReal.measurable_ofReal.comp hJ).mul
    (ENNReal.measurable_ofReal.comp (((measurable_coeff_of_isHolQuadDiff hq y).comp hg).norm))).indicator
      hqc.1.measurableSet

/-- For a matched chart partition the real transported area has total integral
equal to the target quadratic area, and dominates the scaled transverse test
density almost everywhere. -/
theorem transportedQuadraticArea_chartPartition [SecondCountableTopology X] [Nonempty X] {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i))) :
    let μ := chartPartitionMeasure x P
    let g := fun p : ℕ × ℂ => (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal
    let b := fun p : ℕ × ℂ => (transversePullbackDensity q h (x p.1) p.2).toReal
    Measurable g ∧ Integrable g μ ∧ (∫ p, g p ∂μ) = (quadDiffNorm q).toReal ∧
      ∀ᵐ p ∂μ, b p ^ 2 ≤ K * g p := by
  intro μ g b
  let a (p : ℕ × ℂ) := transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2
  have ha : Measurable a := measurable_from_prod_countable_right fun i =>
    measurable_transportedQuadraticArea hq hh (x i) (h (x i))
  have hg : Measurable g := ENNReal.measurable_toReal.comp ha
  have hg₀ (p : ℕ × ℂ) : 0 ≤ g p := ENNReal.toReal_nonneg
  have hreal (p : ℕ × ℂ) : ENNReal.ofReal (g p) = a p :=
    ENNReal.ofReal_toReal (transportedQuadraticArea_ne_top q h (x p.1) (h (x p.1)) p.2)
  have hmass : (∫⁻ p, ENNReal.ofReal (g p) ∂μ) = quadDiffNorm q := by
    simp_rw [hreal]
    rw [lintegral_chartPartitionMeasure x P ha, quadDiffNorm,
      s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hQ]
    refine tsum_congr fun i => ?_
    simp only [one_mul, Function.comp_apply]
    rw [lintegral_qc_chartPiece_image hh (hP.1 i).1 (hP.1 i).2 (hdom i)]
    apply setLIntegral_congr_fun (hP.1 i).2
    intro z hz
    exact indicator_of_mem (hdom i hz) _
  refine ⟨hg, ⟨hg.aestronglyMeasurable, ?_⟩, ?_, ?_⟩
  · apply hasFiniteIntegral_iff_eNorm.2
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hg₀ _)]
    exact hmass.symm ▸ hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg₀) hg.aestronglyMeasurable, hmass]
  · have hb : Measurable b := ENNReal.measurable_toReal.comp
      (measurable_from_prod_countable_right fun i =>
        (isDensityFamily_transversePullbackDensity hq h.continuous).1 (x i))
    rw [show μ = chartPartitionMeasure x P from rfl, chartPartitionMeasure, Measure.ae_sum_iff]
    intro i
    have hm : Measurable (Prod.mk i : ℂ → ℕ × ℂ) := measurable_const.prodMk measurable_id
    have hme : MeasurableSet {p : ℕ × ℂ | b p ^ 2 ≤ K * g p} :=
      measurableSet_le (hb.pow_const 2) (measurable_const.mul hg)
    apply (ae_map_iff (μ := volume.restrict (chartAt ℂ (x i) '' P i)) hm.aemeasurable hme).2
    have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 (x i) (h (x i))
    have hd := ae_mono (Measure.restrict_mono (hdom i) le_rfl) (thm9_3_differentiable_ae hqc)
    filter_upwards [hd, ae_restrict_mem (hP.1 i).2] with z hz hzP
    have hle : transversePullbackDensity q h (x i) z ^ 2 ≤
        ENNReal.ofReal K * transportedQuadraticArea q h (x i) (h (x i)) z := by
      simpa only [transportedQuadraticArea, indicator_of_mem (hdom i hzP)] using
        transversePullbackDensity_sq_le_qcJacobian hh hq _ _ (hdom i hzP) hz
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne
      (transportedQuadraticArea_ne_top q h (x i) (h (x i)) z)) hle
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hqc.2.1)] at ht
    exact ht

end Thurston
