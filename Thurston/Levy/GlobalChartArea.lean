module

public import Thurston.Levy.EventualChartLimits
public import Thurston.Analysis.QuadAreaMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! # The common finite area bound on the assembled limiting surface -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

/-- A uniform upper bound on a finite sum of local areas passes
to pointwise limits of the corresponding coefficients. -/
theorem sum_chart_area_le_of_eventual_bound
    (D : ℕ → Set ℂ) (hD : ∀ i, MeasurableSet (D i))
    (F : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ)
    (hF : ∀ n i, ContinuousOn (F n i) (D i)) (hQ : ∀ i, ContinuousOn (Q i) (D i))
    (hconv : ∀ i z, z ∈ D i → Tendsto (fun n => F n i z) atTop (𝓝 (Q i z)))
    (s : Finset ℕ) {C : ℝ≥0∞}
    (hC : ∀ᶠ n in atTop, (∑ i ∈ s, ∫⁻ z in D i, ‖F n i z‖ₑ) ≤ C) :
    (∑ i ∈ s, ∫⁻ z in D i, ‖Q i z‖ₑ) ≤ C := by
  classical
  let A (G : ℕ → ℂ → ℂ) (p : ℕ × ℂ) := (D p.1).indicator (fun z => ‖G p.1 z‖ₑ) p.2
  have hAm {G : ℕ → ℂ → ℂ} (hG : ∀ i, ContinuousOn (G i) (D i)) : Measurable (A G) := by
    apply measurable_from_prod_countable_right
    intro i
    exact ContinuousOn.measurable_piecewise ((continuous_eNorm.comp_continuousOn (hG i)))
      continuousOn_const (hD i)
  have hpoint (p : ℕ × ℂ) :
      Tendsto (fun n => A (F n) p) atTop (𝓝 (A Q p)) := by
    by_cases hp : p.2 ∈ D p.1
    · simpa only [A, indicator_of_mem hp, Function.comp_def] using
        (continuous_eNorm.tendsto _).comp (hconv p.1 p.2 hp)
    · simp only [A, indicator_of_notMem hp]
      exact tendsto_const_nhds
  let μ := (Measure.count : Measure ℕ).restrict (s : Set ℕ)
  have hint {G : ℕ → ℂ → ℂ} (hG : ∀ i, ContinuousOn (G i) (D i)) :
      (∫⁻ p, A G p ∂μ.prod volume) = ∑ i ∈ s, ∫⁻ z in D i, ‖G i z‖ₑ := by
    rw [lintegral_prod _ (hAm hG).aemeasurable]
    change (∫⁻ i in (s : Set ℕ), (∫⁻ z, (D i).indicator (fun w => ‖G i w‖ₑ) z)
      ∂Measure.count) = _
    rw [lintegral_finset]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.count_singleton, mul_one, lintegral_indicator (hD i)]
  have hB : ∀ᶠ n in atTop, (∫⁻ p, A (F n) p ∂μ.prod volume) ≤ C := by
    filter_upwards [hC] with n hn
    rwa [hint (hF n)]
  rw [← hint hQ]
  calc (∫⁻ p, A Q p ∂μ.prod volume) =
      ∫⁻ p, liminf (fun n => A (F n) p) atTop ∂μ.prod volume :=
        lintegral_congr fun p => (hpoint p).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ p, A (F n) p ∂μ.prod volume) atTop :=
      lintegral_liminf_le' fun n => (hAm (hF n)).aemeasurable
    _ ≤ C := liminf_le_of_frequently_le' hB.frequently

/-- On a chart partition of the limiting surface, the approximating charts
need only share a total area bound for each finite family of partition pieces,
eventually. Tonelli and Fatou on the corresponding finite disjoint union
then give the same area bound for the global limiting differential. -/
theorem quadDiffNorm_le_of_eventual_finite_chart_area_bounds
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a : ℕ → X} {P : ℕ → Set X}
    (hP : IsChartPartition X a P) (F : ℕ → ℕ → ℂ → ℂ) {C : ℝ≥0∞}
    (hF : ∀ n i, ContinuousOn (F n i) (chartAt ℂ (a i) '' P i))
    (hconv : ∀ i z, z ∈ chartAt ℂ (a i) '' P i →
      Tendsto (fun n => F n i z) atTop (𝓝 (q (a i) z)))
    (hC : ∀ s : Finset ℕ, ∀ᶠ n in atTop,
      (∑ i ∈ s, ∫⁻ z in chartAt ℂ (a i) '' P i, ‖F n i z‖ₑ) ≤ C) :
    quadDiffNorm q ≤ C := by
  classical
  let D i := chartAt ℂ (a i) '' P i
  have hqhol : ∀ i, ContinuousOn (q (a i)) (D i) := by
    have hqd : ∀ x, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq.2
    exact fun i => ((hqd (a i)).continuousOn).mono (image_subset_iff.2
      fun _ hx => (chartAt ℂ (a i)).map_source ((hP.1 i).1 hx))
  have hsum (s : Finset ℕ) : (∑ i ∈ s, ∫⁻ z in D i, ‖q (a i) z‖ₑ) ≤ C :=
    sum_chart_area_le_of_eventual_bound D (fun i => (hP.1 i).2) F (fun i => q (a i))
      hF hqhol hconv s (hC s)
  unfold quadDiffNorm
  rw [s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hP]
  simp only [one_mul, ofReal_norm]
  rw [tsum_eq_iSup_sum]
  exact iSup_le hsum

end Thurston
