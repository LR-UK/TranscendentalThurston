module

public import Thurston.Cylinder.SurfaceDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-! # Using one measure space for the L² calculation on a chart partition -/

open Set MeasureTheory LiZhongQC Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The disjoint union of the planar area measures of the chart pieces. -/
def chartPartitionMeasure (x : ℕ → X) (P : ℕ → Set X) : Measure (ℕ × ℂ) :=
  Measure.sum fun i => Measure.map (Prod.mk i) (volume.restrict (chartAt ℂ (x i) '' P i))

/-- An integral for the chart-partition measure is the sum of the planar integrals. -/
theorem lintegral_chartPartitionMeasure (x : ℕ → X) (P : ℕ → Set X)
    {g : ℕ × ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂chartPartitionMeasure x P =
      ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, g (i, z) := by
  rw [chartPartitionMeasure, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  have hm : Measurable (Prod.mk i : ℂ → ℕ × ℂ) := measurable_const.prodMk measurable_id
  exact lintegral_map hg hm

variable [IsManifold 𝓘(ℂ) ω X]

/-- The integral of the square of a density on these product coordinates is
its intrinsic conformal area. -/
theorem lintegral_sq_chartPartitionMeasure_eq_densityArea
    {ρ : X → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) :
    ∫⁻ p, ρ (x p.1) p.2 ^ 2 ∂chartPartitionMeasure x P = densityArea ρ := by
  have hm : Measurable (fun p : ℕ × ℂ => ρ (x p.1) p.2) :=
    measurable_from_prod_countable_right fun i => hρ.1 (x i)
  rw [lintegral_chartPartitionMeasure x P (hm.pow_const 2), densityArea_eq_tsum hρ hP]

/-- Finite-area densities with finite chart coefficients have their usual
squared real integral on the disjoint union of the chart pieces. -/
theorem integral_sq_chartPartitionMeasure_eq_densityArea
    {ρ : X → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    (hρf : ∀ x z, ρ x z ≠ ⊤) (hfin : densityArea ρ ≠ ⊤)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) :
    Integrable (fun p => (ρ (x p.1) p.2).toReal ^ 2) (chartPartitionMeasure x P) ∧
      (∫ p, (ρ (x p.1) p.2).toReal ^ 2 ∂chartPartitionMeasure x P) = (densityArea ρ).toReal := by
  let f := fun p : ℕ × ℂ => (ρ (x p.1) p.2).toReal ^ 2
  have hmρ : Measurable (fun p : ℕ × ℂ => ρ (x p.1) p.2) :=
    measurable_from_prod_countable_right fun i => hρ.1 (x i)
  have hm : Measurable f := (ENNReal.measurable_toReal.comp hmρ).pow_const 2
  have he (p : ℕ × ℂ) : ENNReal.ofReal (f p) = ρ (x p.1) p.2 ^ 2 := by
    dsimp [f]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hρf _ _)]
  have hI : (∫⁻ p, ENNReal.ofReal (f p) ∂chartPartitionMeasure x P) = densityArea ρ := by
    simp_rw [he]
    exact lintegral_sq_chartPartitionMeasure_eq_densityArea hρ hP
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · apply hasFiniteIntegral_iff_eNorm.2
    have hnorm (p : ℕ × ℂ) : ‖f p‖ₑ = ENNReal.ofReal (f p) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    change (∫⁻ p, ‖f p‖ₑ ∂chartPartitionMeasure x P) < ⊤
    simp_rw [hnorm]
    rw [hI]
    exact hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hm.aestronglyMeasurable, hI]

end Thurston
