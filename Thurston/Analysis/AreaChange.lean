module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! # The area of a transferred coefficient (ANSWER Q0004, step L4(d6))

For an injective `g` on a measurable `N ⊆ ℂ` and a density `h`, if `‖Dg‖² ≤ K |det Dg|` almost
everywhere at points of differentiability, then
`∫_N h(g)² ‖Dg‖² ≤ K ∫_{g(N)} h²`.

**Proof.** Off the (measurable) differentiability set the derivative is `0`. On it, Mathlib's change
of variables `lintegral_image_eq_lintegral_abs_det_fderiv_mul` applies; the image of the
differentiability set lies in `g(N)`.

With `K = e^{2t}` on `V` (`norm_sq_fderiv_comp_unstretch_neg`) and `K = 1` on `E`
(`norm_sq_fderiv_of_dzbar_eq_zero`) this is the manuscript's area rule.

* `lintegral_sq_mul_norm_fderiv_le`.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- **Area of a transferred coefficient.** -/
theorem lintegral_sq_mul_norm_fderiv_le {g : ℂ → ℂ} {N : Set ℂ} (hN : MeasurableSet N)
    (hg : InjOn g N) (h : ℂ → ℝ≥0∞) {K : ℝ}
    (hK : ∀ᵐ z ∂volume, z ∈ N → DifferentiableAt ℝ g z →
      ‖fderiv ℝ g z‖ ^ 2 ≤ K * |(fderiv ℝ g z).det|) :
    ∫⁻ z in N, h (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∫⁻ w in g '' N, h w ^ 2 := by
  set S := N ∩ {z | DifferentiableAt ℝ g z} with hS
  have hSm : MeasurableSet S := hN.inter (measurableSet_of_differentiableAt ℝ g)
  have hSN : S ⊆ N := inter_subset_left
  -- off `S` the integrand vanishes
  have h1 : ∫⁻ z in N, h (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2 =
      ∫⁻ z in S, h (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2 := by
    rw [← lintegral_indicator hN, ← lintegral_indicator hSm]
    refine lintegral_congr fun z => ?_
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS, indicator_of_mem (hSN hzS)]
    · rw [indicator_of_notMem hzS]
      by_cases hzN : z ∈ N
      · have hnd : ¬ DifferentiableAt ℝ g z := fun hd => hzS ⟨hzN, hd⟩
        rw [indicator_of_mem hzN, fderiv_zero_of_not_differentiableAt hnd]
        simp
      · rw [indicator_of_notMem hzN]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
    (fun z hz => (hz.2.hasFDerivAt).hasFDerivWithinAt) (hg.mono hSN) (fun w => h w ^ 2)
  rw [h1]
  calc ∫⁻ z in S, h (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2
      ≤ ∫⁻ z in S, ENNReal.ofReal K *
          (ENNReal.ofReal |(fderiv ℝ g z).det| * h (g z) ^ 2) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hSm).2 ?_)
        filter_upwards [hK] with z hz hzS
        have hb := hz hzS.1 hzS.2
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), mul_comm (h (g z) ^ 2),
          ← mul_assoc, ← ENNReal.ofReal_mul' (abs_nonneg _)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb) le_rfl
    _ = ENNReal.ofReal K * ∫⁻ w in g '' S, h w ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchange]
    _ ≤ ENNReal.ofReal K * ∫⁻ w in g '' N, h w ^ 2 := by
        gcongr

end Thurston
