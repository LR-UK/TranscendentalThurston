module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! # Holomorphic functions that are a.e. positive real (strict decrease, SD1)

**Lemma** (`exists_pos_const_of_ae_real_pos`). A holomorphic function on a nonempty connected open
set of `ℂ` that is a positive real number almost everywhere is a positive constant.

**Proof.** The imaginary part is continuous and vanishes almost everywhere, hence everywhere on
the open set (`eqOn_open_of_ae_eq`). A nonconstant holomorphic function is an open map (open
mapping theorem), but its image lies in the real axis, which has empty interior.
-/

open MeasureTheory Set Filter Topology

namespace Thurston

/-- **A.e. positive real holomorphic functions are positive constants.** -/
theorem exists_pos_const_of_ae_real_pos {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hne : V.Nonempty) (hf : DifferentiableOn ℂ f V)
    (hpos : ∀ᵐ z ∂volume, z ∈ V → (f z).im = 0 ∧ 0 < (f z).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ V, f z = c := by
  -- the imaginary part vanishes on `V`
  have hcont : ContinuousOn (fun z => (f z).im) V :=
    Complex.continuous_im.comp_continuousOn hf.continuousOn
  have him : EqOn (fun z => (f z).im) (fun _ => (0 : ℝ)) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hV hcont continuousOn_const
    refine (ae_restrict_iff' hV.measurableSet).2 ?_
    filter_upwards [hpos] with z hz hzV
    exact (hz hzV).1
  -- by the open mapping theorem `f` is constant
  have han : AnalyticOnNhd ℂ f V := hf.analyticOnNhd hV
  rcases han.is_constant_or_isOpen hVc with ⟨w, hw⟩ | hopen
  · -- the constant is a positive real
    obtain ⟨z₀, hz₀⟩ := hne
    have hVpos : volume V ≠ 0 := (hV.measure_pos volume ⟨z₀, hz₀⟩).ne'
    have hex : ∃ z ∈ V, (f z).im = 0 ∧ 0 < (f z).re := by
      by_contra hcon
      push_neg at hcon
      apply hVpos
      rw [ae_iff] at hpos
      refine measure_mono_null (fun z hz => ?_) hpos
      simp only [mem_setOf_eq, Classical.not_imp, not_and, not_lt]
      exact ⟨hz, hcon z hz⟩
    obtain ⟨z, hzV, hzim, hzre⟩ := hex
    refine ⟨w.re, ?_, fun y hy => ?_⟩
    · rw [← hw z hzV]; exact hzre
    · rw [hw y hy]
      apply Complex.ext
      · simp
      · rw [← hw z hzV]; simpa using hzim
  · exfalso
    obtain ⟨z₀, hz₀⟩ := hne
    have hO : IsOpen (f '' V) := hopen V subset_rfl hV
    have hsub : f '' V ⊆ {w : ℂ | w.im = 0} := by
      rintro _ ⟨z, hz, rfl⟩
      exact him hz
    -- an open subset of the real axis is empty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (f z₀) ⟨z₀, hz₀, rfl⟩
    have hmem : f z₀ + (ε / 2 : ℝ) * Complex.I ∈ Metric.ball (f z₀) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h1 := hsub (hball hmem)
    have h2 : (f z₀).im = 0 := him hz₀
    simp only [mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, h2] at h1
    linarith

end Thurston
