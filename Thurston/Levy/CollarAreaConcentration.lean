module

public import Thurston.Levy.PositiveCollarMode
public import Thurston.Levy.GeometricOmittedCollarArea
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

/-! # Loss of flat area outside long cylinders in a degenerating collar -/

open Complex Set Filter Topology MeasureTheory Asymptotics
open scoped Real ENNReal

noncomputable section

namespace Thurston

/-- For a sequence of logarithmic collars, once the constant-mode masses
converge, the flat area outside long cylinders and fixed end bands is
arbitrarily small. The region `S n` may be taken to be the union of the
long maximal cylinders in the ambient flat surface, pulled to the chart. -/
theorem exists_end_width_eventually_collar_omitted_area_lt
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (Φ : ℕ → ℂ → ℂ) (a : ℕ → ℂ)
    {C δ : ℝ} (hC : 0 ≤ C)
    (hMode : Tendsto (fun n => L n * ‖a n‖) atTop (𝓝 δ))
    (hΦ : ∀ᶠ n in atTop, DifferentiableOn ℂ (Φ n ∘ exp) (strip 0 (L n)))
    (herror : ∀ᶠ n in atTop, ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L n - w.re →
      ‖Φ n (exp w) - a n‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L n - w.re))))
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) (S : ℕ → Set ℂ)
    (hS : ∀ n (E : ConfAnnulus ℂ) (c : ℂ), c ≠ 0 → K₀ < E.mod →
      E.e '' E.dom ⊆ LiZhongQC.annulus 1 (Real.exp (L n)) →
      (∀ ξ ∈ E.dom, Φ n (E.e ξ) / E.e ξ ^ 2 * deriv E.e ξ ^ 2 = c / ξ ^ 2) →
      E.e '' E.dom ⊆ S n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      (∫⁻ z in LiZhongQC.annulus (Real.exp T) (Real.exp (L n - T)) \ S n,
        ENNReal.ofReal (‖Φ n z‖ / ‖z‖ ^ 2)) < ENNReal.ofReal ε := by
  let b := ε / (16 * π)
  have hb : 0 < b := by dsimp [b]; positivity
  have hdec : Tendsto (fun T : ℝ => C * Real.exp (-T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨T, hT₁, hT⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hdec.eventually (gt_mem_nhds hb))).exists
  refine ⟨T, hT₁, ?_⟩
  have hδ : 0 ≤ δ := ge_of_tendsto hMode (by
    filter_upwards [hL.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    exact mul_nonneg hn (norm_nonneg _))
  rcases hδ.eq_or_lt with hδ | hδ
  · have hz : ∀ᶠ n in atTop, L n * ‖a n‖ < b :=
      (hδ.symm ▸ hMode).eventually (gt_mem_nhds hb)
    filter_upwards [hL.eventually (eventually_gt_atTop (2 * T)), herror, hz] with n hLn he hn
    refine lt_of_le_of_lt (lintegral_mono_set sdiff_subset) ?_
    refine (lintegral_middle_collar_le hC hT₁ hLn he).trans_lt ?_
    apply (ENNReal.ofReal_lt_ofReal_iff hε).2
    have ha : ‖a n‖ * (L n - 2 * T) ≤ L n * ‖a n‖ := by
      rw [mul_comm (L n)]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hbound : 2 * π * (‖a n‖ * (L n - 2 * T) + 2 * C * Real.exp (-T)) < 2 * π * (3 * b) :=
      mul_lt_mul_of_pos_left (by linarith [ha, hn, hT]) (by positivity)
    exact hbound.trans (by dsimp [b]; field_simp; linarith)
  · let V (n : ℕ) := 3 * Real.log (L n) + 3
    have hm : ∀ᶠ n in atTop, δ / 2 ≤ L n * ‖a n‖ :=
      (hMode.eventually (lt_mem_nhds (half_lt_self hδ))).mono fun _ hn => hn.le
    have hc := eventually_exists_central_flat_cylinder_of_positive_mode L hL Φ a
      hC (half_pos hδ) hm hΦ herror
    have hlogdiv : Tendsto (fun n => Real.log (L n) / L n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    have hconst : Tendsto (fun n => 3 / L n) atTop (𝓝 0) := hL.const_div_atTop 3
    have hv : Tendsto (fun n => V n / L n) atTop (𝓝 0) := by
      simpa only [V, add_div, mul_div_assoc, mul_zero, add_zero] using (hlogdiv.const_mul 3).add hconst
    have hV : Tendsto V atTop atTop := by
      have hh : Tendsto (fun n => 3 * Real.log (L n)) atTop atTop :=
        (Real.tendsto_log_atTop.comp hL).const_mul_atTop (by norm_num)
      refine tendsto_atTop.2 fun b => ((tendsto_atTop.1 hh) b).mono ?_
      intro n hn
      dsimp [V]
      linarith
    have hvsmall : ∀ᶠ n in atTop, 2 * V n < L n := by
      filter_upwards [hv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hL.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hLn
      have := (div_lt_iff₀ hLn).1 hn
      linarith
    have hp : Tendsto (fun n => ‖a n‖ * V n) atTop (𝓝 0) := by
      have hprod := hMode.mul hv
      rw [mul_zero] at hprod
      apply hprod.congr'
      filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      change L n * ‖a n‖ * (V n / L n) = ‖a n‖ * V n
      field_simp [ne_of_gt hn]
    have hlarge : ∀ᶠ n in atTop, K₀ < ENNReal.ofReal ((L n / 2 - 2) / (2 * π)) := by
      filter_upwards [hL.eventually (eventually_gt_atTop (2 * (2 + 2 * π * K₀.toReal)))] with n hn
      rw [← ENNReal.ofReal_toReal hK₀]
      have hbnd : K₀.toReal < (L n / 2 - 2) / (2 * π) :=
        (lt_div_iff₀ Real.two_pi_pos).2 (by linarith)
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hbnd)).2 hbnd
    filter_upwards [hc, herror, hvsmall, hV.eventually (eventually_gt_atTop T),
      hp.eventually (gt_mem_nhds hb), hlarge] with n hn he hvs hTV hpn hkn
    obtain ⟨E, c, hc₀, -, hmod, hcen, hAnn, hcoeff⟩ := hn
    have hES := hS n E c hc₀ (hkn.trans_le hmod) hAnn hcoeff
    have hcoord : V n - 1 = 3 * Real.log (L n) + 2 := by dsimp [V]; ring
    have hcen' : LiZhongQC.annulus (Real.exp (V n - 1))
        (Real.exp (L n - (V n - 1))) ⊆ S n := by
      rw [hcoord, show L n - (3 * Real.log (L n) + 2) = L n - 3 * Real.log (L n) - 2 by ring]
      exact hcen.trans hES
    refine (lintegral_collar_sdiff_central_cylinder_le hC hT₁ hTV hvs he hcen').trans_lt ?_
    apply (ENNReal.ofReal_lt_ofReal_iff hε).2
    have hcoef : ‖a n‖ * (V n - T) ≤ ‖a n‖ * V n :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have heC : C * Real.exp (-(L n - V n)) ≤ C * Real.exp (-T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC
    have hbound : 4 * π * (‖a n‖ * (V n - T) + C * (Real.exp (-T) + Real.exp (-(L n - V n)))) <
        4 * π * (3 * b) := mul_lt_mul_of_pos_left (by linarith [hcoef, hpn, heC, hT]) (by positivity)
    exact hbound.trans (by dsimp [b]; field_simp; linarith)

end Thurston
