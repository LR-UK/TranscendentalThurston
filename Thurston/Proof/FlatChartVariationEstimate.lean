module
public import Thurston.Levy.ChartFlatLength

@[expose] public section

open Set MeasureTheory LiZhongQC
open scoped ENNReal Interval

namespace Thurston

/-- On one chart interval, flat length is bounded by the sum of the
horizontal and vertical variations of a continuous square root. -/
theorem chart_lintegral_le_flat_variations
    (q : ℂ → ℂ) (p b : ℝ → ℂ) {s t : ℝ} (hst : s ≤ t)
    (hRoot : ∀ u ∈ Ioo s t, b u ^ 2 = q (p u))
    (hRe : IntervalIntegrable (fun u => |(b u * deriv p u).re|) volume s t)
    (hIm : IntervalIntegrable (fun u => |(b u * deriv p u).im|) volume s t) :
    (∫⁻ u in Ioo s t, phiDensity q (p u) * ‖deriv p u‖ₑ) ≤
      ENNReal.ofReal ((∫ u in s..t, |(b u * deriv p u).re|) +
        (∫ u in s..t, |(b u * deriv p u).im|)) := by
  let x (u : ℝ) := |(b u * deriv p u).re|
  let y (u : ℝ) := |(b u * deriv p u).im|
  have hInt : Integrable (fun u => x u + y u) (volume.restrict (Ioo s t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).1 (hRe.add hIm))
  have hNonneg : ∀ᵐ u ∂(volume.restrict (Ioo s t)), 0 ≤ x u + y u :=
    Filter.Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [← intervalIntegral.integral_add hRe hIm, intervalIntegral.integral_of_le hst,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  have hDensity : phiDensity q (p u) = ENNReal.ofReal ‖b u‖ := by
    rw [phiDensity, ← hRoot u hu, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [hDensity, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul]
  exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)

end Thurston

