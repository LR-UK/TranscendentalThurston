module

public import Thurston.Analysis.ChartRegionTransport
public import LiZhongQC.Lemmas.FiniteTypeCover

@[expose] public section

/-! # Intrinsic positive area of a quadratic differential on measurable regions -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X]

/-- A restriction of quadratic area to a measurable region has the intrinsic
surface integral of the region's indicator. -/
theorem chartDensityMeasure_transverse_id_eq_surfaceIntegral {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    {W : Set X} (hW : MeasurableSet W) :
    chartDensityMeasure (transversePullbackDensity q id) x P W =
      surfaceIntegral q (fun y z => W.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt ℂ y).symm z)) := by
  rw [chartDensityMeasure_transverse_id_apply hq hP hW, s26v_surfaceIntegral_eq_tsum hq _ hP]
  refine tsum_congr fun i => ?_
  let C := chartAt ℂ (x i) '' P i
  let D := chartAt ℂ (x i) '' (P i ∩ W)
  have hD : MeasurableSet D := measurableSet_chartPiece_inter hP hW i
  have hDC : D ⊆ C := image_mono inter_subset_left
  have hm (z : ℂ) (hz : z ∈ C) : z ∈ D ↔ (chartAt ℂ (x i)).symm z ∈ W := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hsrc := (hP.1 i).1 hy
    rw [(chartAt ℂ (x i)).left_inv hsrc]
    constructor
    · rintro ⟨w, hw, he⟩
      exact ((chartAt ℂ (x i)).injOn ((hP.1 i).1 hw.1) hsrc he) ▸ hw.2
    · exact fun hw => ⟨y, ⟨hy, hw⟩, rfl⟩
  change (∫⁻ z in D, ENNReal.ofReal ‖q (x i) z‖) = ∫⁻ z in C,
    W.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt ℂ (x i)).symm z) * ENNReal.ofReal ‖q (x i) z‖
  rw [← inter_eq_left.2 hDC, ← Measure.restrict_restrict hD, ← lintegral_indicator hD]
  apply setLIntegral_congr_fun (hP.1 i).2
  intro z hz
  by_cases hzD : z ∈ D
  · simp only [indicator_of_mem hzD, indicator_of_mem ((hm z hz).1 hzD), one_mul]
  · simp only [indicator_of_notMem hzD, indicator_of_notMem (fun h => hzD ((hm z hz).2 h)), zero_mul]

/-- The positive measure of a holomorphic quadratic differential is
independent of all choices of measurable chart partition. -/
theorem chartDensityMeasure_transverse_id_eq_of_partitions {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {x y : ℕ → X} {P Q : ℕ → Set X}
    (hP : IsChartPartition X x P) (hQ : IsChartPartition X y Q) :
    chartDensityMeasure (transversePullbackDensity q id) x P =
      chartDensityMeasure (transversePullbackDensity q id) y Q := by
  ext W hW
  rw [chartDensityMeasure_transverse_id_eq_surfaceIntegral hq hP hW,
    chartDensityMeasure_transverse_id_eq_surfaceIntegral hq hQ hW]

variable [SecondCountableTopology X] [Nonempty X]

/-- Choose one partition only to define the intrinsic positive quadratic area
measure. Its value on every measurable region is independent of the choice. -/
def quadAreaMeasure (q : X → ℂ → ℂ) : Measure X :=
  let data := s82cmp_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  chartDensityMeasure (transversePullbackDensity q id) data.choose data.choose_spec.choose

/-- Any chart partition may be used to compute the intrinsic measure. -/
theorem quadAreaMeasure_eq_chartDensityMeasure {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) :
    quadAreaMeasure q = chartDensityMeasure (transversePullbackDensity q id) x P := by
  let D := s82cmp_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  change chartDensityMeasure (transversePullbackDensity q id) D.choose D.choose_spec.choose = _
  exact chartDensityMeasure_transverse_id_eq_of_partitions hq D.choose_spec.choose_spec.1 hP

/-- The mass of the intrinsic measure is the absolute area of the differential. -/
theorem quadAreaMeasure_univ {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    quadAreaMeasure q univ = quadDiffNorm q := by
  obtain ⟨x, P, hP, -⟩ := s82cmp_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  rw [quadAreaMeasure_eq_chartDensityMeasure hq hP,
    chartDensityMeasure_univ (isDensityFamily_transversePullbackDensity hq continuous_id) hP,
    densityArea_transversePullback_id hq hP]

end Thurston
