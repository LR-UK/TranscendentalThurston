module

public import LiZhongQC.Ch01.S04_ModulusExtremalLength
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Null sets on almost every circle (Q0002 step L4(d))

A planar null set meets almost every circle `|z| = r` in a set of angular measure zero (polar
coordinates, Li–Zhong `lintegral_annulus_mul_inv_norm`). Used to evaluate the derivative of the
inverse marking on almost every testing circle.

* `ae_circle_notMem_of_null`, `ae_log_of_ae`, `ae_logCircle_notMem_of_null`.
* `ae_exp_of_ae`, `ae_polar_length_of_log`: log-polar to polar form of circle lengths.
-/

open Set MeasureTheory Complex LiZhongQC
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- **A planar null set misses almost every point of almost every circle.** -/
theorem ae_circle_notMem_of_null {r₁ r₂ : ℝ} (h₁ : 0 < r₁) {N : Set ℂ} (hN : volume N = 0) :
    ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)), ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      Complex.polarCoord.symm (r, θ) ∉ N := by
  set T := toMeasurable volume N with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : volume T = 0 := by rw [hT, measure_toMeasurable]; exact hN
  set ρ : ℂ → ℝ≥0∞ := T.indicator 1 with hρ
  have hρm : Measurable ρ := measurable_one.indicator hTm
  have hzero : ∫⁻ r in Ioo r₁ r₂, ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ)) = 0 := by
    rw [← lintegral_annulus_mul_inv_norm h₁ hρm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hae : ∀ᵐ z ∂volume, z ∉ T := measure_eq_zero_iff_ae_notMem.1 hT0
    filter_upwards [ae_restrict_of_ae hae] with z hz
    simp [hρ, indicator_of_notMem hz]
  have hpm : Measurable fun p : ℝ × ℝ => ρ (Complex.polarCoord.symm p) :=
    hρm.comp continuous_complex_polarCoord_symm.measurable
  have hinner : Measurable fun r : ℝ =>
      ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ)) :=
    hpm.lintegral_prod_right'
  have hae := (lintegral_eq_zero_iff hinner).1 hzero
  filter_upwards [hae] with r hr
  have hr' : ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ)) = 0 := hr
  have hθm : Measurable fun θ : ℝ => ρ (Complex.polarCoord.symm (r, θ)) :=
    hpm.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hθm).1 hr'] with θ hθ hNθ
  have hmem : Complex.polarCoord.symm (r, θ) ∈ T := subset_toMeasurable _ _ hNθ
  have : ρ (Complex.polarCoord.symm (r, θ)) = 1 := by rw [hρ, indicator_of_mem hmem]; rfl
  rw [show ρ (Complex.polarCoord.symm (r, θ)) = 0 from hθ] at this
  exact zero_ne_one this


/-- Almost every radius gives almost every logarithmic radius (`log` maps null sets to null
sets on `r > 0`). -/
theorem ae_log_of_ae {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) {P : ℝ → Prop}
    (h : ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)), P r) :
    ∀ᵐ s ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), P (Real.exp s) := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h ⊢
  set A := {r | ¬P r} ∩ Ioo r₁ r₂ with hA
  have hsub : {s | ¬P (Real.exp s)} ∩ Ioo (Real.log r₁) (Real.log r₂) ⊆ Real.log '' A := by
    rintro s ⟨hs, hsI⟩
    refine ⟨Real.exp s, ⟨hs, ?_, ?_⟩, Real.log_exp s⟩
    · rw [← Real.exp_log h0]; exact Real.exp_lt_exp.2 hsI.1
    · rw [← Real.exp_log (h0.trans h12)]; exact Real.exp_lt_exp.2 hsI.2
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (fun r hr => ?_) h)
  exact (Real.differentiableAt_log (h0.trans hr.2.1).ne').differentiableWithinAt


/-- **From log-radii to radii**: a property of almost every log-radius `s ∈ (log r₁, log r₂)` holds
at `log r` for almost every radius `r ∈ (r₁, r₂)` (`exp` maps null sets to null sets). -/
theorem ae_exp_of_ae {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), P s) :
    ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)), P (Real.log r) := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h ⊢
  set A := {s | ¬P s} ∩ Ioo (Real.log r₁) (Real.log r₂) with hA
  have hsub : {r | ¬P (Real.log r)} ∩ Ioo r₁ r₂ ⊆ Real.exp '' A := by
    rintro r ⟨hr, hrI⟩
    have hr0 : 0 < r := h0.trans hrI.1
    refine ⟨Real.log r, ⟨hr, Real.log_lt_log h0 hrI.1, Real.log_lt_log hr0 hrI.2⟩,
      Real.exp_log hr0⟩
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (fun s _ => Real.differentiableAt_exp.differentiableWithinAt) h)

/-- **Circle lengths: log-polar form to polar form** (the length clause of `CylinderDensityHyp`). -/
theorem ae_polar_length_of_log (g : ℂ → ℝ≥0∞) {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    {L : ℝ≥0∞}
    (h : ∀ᵐ s ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      L ≤ ENNReal.ofReal (Real.exp s) * ∫⁻ θ in Ioo (-π) π, g (exp ((s : ℂ) + (θ : ℂ) * I))) :
    ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)),
      L ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, g (Complex.polarCoord.symm (r, θ)) := by
  filter_upwards [ae_exp_of_ae h0 h12 h, ae_restrict_mem measurableSet_Ioo] with r hr hrI
  have hr0 : 0 < r := h0.trans hrI.1
  have e : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = exp (((Real.log r : ℝ) : ℂ) + (θ : ℂ) * I) :=
    fun θ => by
      rw [Complex.polarCoord_symm_apply, exp_add, ← ofReal_exp, Real.exp_log hr0]
      congr 1
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp_rw [e]
  rwa [Real.exp_log hr0] at hr
/-- **A planar null set misses almost every point of almost every log-polar circle.** -/
theorem ae_logCircle_notMem_of_null {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h12 : r₁ < r₂) {N : Set ℂ}
    (hN : volume N = 0) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (-π) π)), exp ((s : ℂ) + (θ : ℂ) * I) ∉ N := by
  filter_upwards [ae_log_of_ae h₁ h12 (ae_circle_notMem_of_null (r₂ := r₂) h₁ hN)] with s hs
  filter_upwards [hs] with θ hθ
  have e : Complex.polarCoord.symm (Real.exp s, θ) = exp ((s : ℂ) + (θ : ℂ) * I) := by
    rw [Complex.polarCoord_symm_apply, exp_add, ← ofReal_exp]
    congr 1
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rwa [e] at hθ
end Thurston
