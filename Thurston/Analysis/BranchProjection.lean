module

public import Thurston.Analysis.BranchNormal

@[expose] public section

/-! # Integrating the real projection of a quadratic-differential branch sum -/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

variable {Z ι : Type*} [MeasurableSpace Z] [Countable ι] {μ : Measure Z}

/-- Finite total absolute area gives absolute summability at almost every point. -/
theorem ae_branch_norm_summable {b : ι → Z → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (b i) μ)
    (hfin : (∑' i, ∫⁻ z, ‖b i z‖ₑ ∂μ) ≠ ⊤) :
    ∀ᵐ z ∂μ, Summable fun i => ‖b i z‖ := by
  have he (i : ι) : AEMeasurable (fun z => ‖b i z‖ₑ) μ := (hm i).eNorm
  rw [← lintegral_tsum he] at hfin
  filter_upwards [ae_lt_top' (AEMeasurable.tsum he) hfin] with z hz
  simpa only [← coe_nnNorm] using (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hz.ne :
    Summable (fun i => (‖b i z‖₊ : ℝ)))

/-- The real projection of the branch sum in any measurable unit direction
has integral equal to the sum of the individual real projections. -/
theorem integral_branch_projection {b : ι → Z → ℂ} {u : Z → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (b i) μ)
    (hu : AEStronglyMeasurable u μ) (hub : ∀ᵐ z ∂μ, ‖u z‖ ≤ 1)
    (hfin : (∑' i, ∫⁻ z, ‖b i z‖ₑ ∂μ) ≠ ⊤) :
    (∫ z, (u z * (∑' i, b i z)).re ∂μ) =
      ∑' i, ∫ z, (u z * b i z).re ∂μ := by
  let c (i : ι) (z : Z) : ℝ := (u z * b i z).re
  have hc (i : ι) : AEStronglyMeasurable (c i) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable (hu.mul (hm i))
  have hcle (i : ι) : ∀ᵐ z ∂μ, ‖c i z‖ ≤ ‖b i z‖ := hub.mono fun z hz => by
    rw [Real.norm_eq_abs]
    calc
      |(u z * b i z).re| ≤ ‖u z * b i z‖ := Complex.abs_re_le_norm _
      _ = ‖u z‖ * ‖b i z‖ := norm_mul _ _
      _ ≤ ‖b i z‖ := by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (b i z))
  have hcf : (∑' i, ∫⁻ z, ‖c i z‖ₑ ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (tsum_le_tsum fun i => lintegral_mono_ae ?_)
    filter_upwards [hcle i] with z hz
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz
  rw [← integral_tsum hc hcf]
  apply integral_congr_ae
  filter_upwards [ae_branch_norm_summable hm hfin] with z hz
  change (u z * (∑' i, b i z)).re = ∑' i, (u z * b i z).re
  rw [← tsum_mul_left]
  exact Complex.reCLM.map_tsum (hz.of_norm.mul_left (u z))

end Thurston
