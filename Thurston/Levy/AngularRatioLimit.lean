module

public import Thurston.Levy.AngleLimit
public import Thurston.Analysis.AngularEnergy
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! # Limits of the actual signed angular loss on a surviving sheet -/

open Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate ENNReal

noncomputable section

namespace Thurston

/-- On a nonzero reference coefficient the signed projection is the real
part of the ratio, weighted by the reference modulus. -/
theorem quadraticProjection_eq_norm_mul_re_ratio {Q R : ℂ} (hQ : Q ≠ 0) :
    quadraticProjection Q R = ‖Q‖ * (R / Q).re := by
  have he := quadraticProjection_mul Q R Q⁻¹
  rw [mul_inv_cancel₀ hQ, ← div_eq_mul_inv, norm_inv] at he
  have h1 : quadraticProjection 1 (R / Q) = (R / Q).re := by simp [quadraticProjection]
  rw [h1] at he
  rw [he, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hQ), one_mul]

/-- The angular loss is continuous wherever the reference direction is
nonzero. The other coefficient may vanish there. -/
theorem continuousAt_quadratic_defect {p : ℂ × ℂ} (h : p.1 ≠ 0) :
    ContinuousAt (fun w : ℂ × ℂ => ‖w.2‖ - quadraticProjection w.1 w.2) p := by
  have hnorm : (‖p.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  unfold quadraticProjection
  exact continuous_snd.continuousAt.norm.sub (Complex.continuous_re.continuousAt.comp
    ((((continuous_star.continuousAt.comp continuous_fst.continuousAt)).div
      (Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt.norm) hnorm).mul
      continuous_snd.continuousAt))

/-- If the actual integrated angular loss tends to zero on the selected
disc, the surviving holomorphic differential agrees with a positive
constant multiple of the limiting base direction on its component. -/
theorem exists_pos_const_mul_of_vanishing_quadratic_defect
    {U D : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hD : IsOpen D) (hDconn : IsPreconnected D) (hDU : D ⊆ U)
    {Q R : ℂ → ℂ} (hQ : AnalyticOnNhd ℂ Q U) (hR : AnalyticOnNhd ℂ R U)
    (hQne : ∀ z ∈ D, Q z ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hRne : R z₀ ≠ 0)
    {q r : ℕ → ℂ → ℂ} (hq : ∀ n, ContinuousOn (q n) D) (hr : ∀ n, ContinuousOn (r n) D)
    (hqconv : ∀ z ∈ D, Tendsto (fun n => q n z) atTop (𝓝 (Q z)))
    (hrconv : ∀ z ∈ D, Tendsto (fun n => r n z) atTop (𝓝 (R z)))
    (hri : ∀ n, IntegrableOn (r n) D)
    (hdef : Tendsto (fun n => ∫ z in D, ‖r n z‖ - quadraticProjection (q n z) (r n z)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ U, R z = c * Q z := by
  let μ := volume.restrict D
  let B (n : ℕ) (z : ℂ) := ‖r n z‖ - quadraticProjection (q n z) (r n z)
  let A (z : ℂ) := ‖R z‖ - quadraticProjection (Q z) (R z)
  have h0 (q r : ℂ) : 0 ≤ ‖r‖ - quadraticProjection q r :=
    sub_nonneg.2 ((le_abs_self _).trans (abs_quadraticProjection_le_norm _ _))
  have hA : ContinuousOn A D := by
    intro z hz
    have hcont : ContinuousWithinAt (fun w => (Q w, R w)) D z :=
      (((hQ z (hDU hz)).continuousAt.continuousWithinAt).prodMk
        ((hR z (hDU hz)).continuousAt.continuousWithinAt))
    exact (continuousAt_quadratic_defect (hQne z hz)).comp_continuousWithinAt hcont
  have hconv (z : ℂ) (hz : z ∈ D) : Tendsto (fun n => B n z) atTop (𝓝 (A z)) :=
    (continuousAt_quadratic_defect (hQne z hz)).tendsto.comp
      ((hqconv z hz).prodMk_nhds (hrconv z hz))
  have hBm (n : ℕ) : AEMeasurable (B n) μ := by
    have hqm : AEMeasurable (q n) μ := ((hq n).aestronglyMeasurable hD.measurableSet).aemeasurable
    have hrm : AEMeasurable (r n) μ := ((hr n).aestronglyMeasurable hD.measurableSet).aemeasurable
    have hpm : AEMeasurable (fun z => quadraticProjection (q n z) (r n z)) μ := by
      unfold quadraticProjection
      exact Complex.continuous_re.measurable.comp_aemeasurable
        (((continuous_star.measurable.comp_aemeasurable hqm).div
          (Complex.continuous_ofReal.measurable.comp_aemeasurable hqm.norm)).mul hrm)
    exact hrm.norm.sub hpm
  have hBi (n : ℕ) : Integrable (B n) μ := by
    apply ((hri n).norm.const_mul 2).mono' (hBm n).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (h0 (q n z) (r n z))]
      have h := neg_le_of_abs_le (abs_quadraticProjection_le_norm (q n z) (r n z))
      change ‖r n z‖ - quadraticProjection (q n z) (r n z) ≤ 2 * ‖r n z‖
      linarith
  have hlin : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (B n z) ∂μ) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫⁻ z, ENNReal.ofReal (B n z) ∂μ) = ENNReal.ofReal (∫ z, B n z ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hBi n) (Eventually.of_forall fun z => h0 _ _)).symm
    simp_rw [he]
    change Tendsto (ENNReal.ofReal ∘
      (fun n => ∫ z in D, ‖r n z‖ - quadraticProjection (q n z) (r n z))) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hdef
  have hF : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    calc (∫⁻ z, ENNReal.ofReal (A z) ∂μ)
        = ∫⁻ z, liminf (fun n => ENNReal.ofReal (B n z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hconv z hz)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (B n z) ∂μ) atTop :=
        lintegral_liminf_le' fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hBm n)
      _ = 0 := hlin.liminf_eq
  have hAZ : A =ᵐ[μ] 0 := by
    have ham : AEMeasurable (fun z => ENNReal.ofReal (A z)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hA.aestronglyMeasurable hD.measurableSet).aemeasurable
    filter_upwards [(lintegral_eq_zero_iff' ham).1 hF] with z hz
    have hz' : A z ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
    exact le_antisymm hz' (h0 _ _)
  have hAz : EqOn A 0 D := Measure.eqOn_open_of_ae_eq hAZ hD hA continuousOn_const
  apply exists_pos_const_mul_of_zero_defect hU hUconn hR hQ hD hDconn hDU hz₀ hQne hRne
  intro z hz
  have hn : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.2 (hQne z hz)
  have he : ‖R z‖ = ‖Q z‖ * ‖R z / Q z‖ := by
    rw [norm_div, mul_div_assoc', mul_div_cancel_left₀ _ hn]
  have hh := hAz hz
  change ‖R z‖ - quadraticProjection (Q z) (R z) = 0 at hh
  rw [quadraticProjection_eq_norm_mul_re_ratio (hQne z hz), he, ← mul_sub] at hh
  exact (mul_eq_zero.1 hh).resolve_left hn

end Thurston
