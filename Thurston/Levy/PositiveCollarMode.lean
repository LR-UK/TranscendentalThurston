module

public import Thurston.Levy.CentralFlatCylinder
public import Thurston.Levy.LogarithmicCollar

@[expose] public section

/-! # A positive limiting constant mode produces a long flat cylinder -/

open Complex Set Filter Topology
open scoped Real ENNReal

noncomputable section

namespace Thurston

/-- When `L |a|` stays positive along a degenerating collar, the strip
trimmed by `3 log L` has relative coefficient error of order `L⁻²`.
It therefore contains a genuine flat cylinder of diverging modulus, with
its entire central annulus included. -/
theorem eventually_exists_central_flat_cylinder_of_positive_mode
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (Φ : ℕ → ℂ → ℂ) (a : ℕ → ℂ)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hmass : ∀ᶠ n in atTop, m ≤ L n * ‖a n‖)
    (hΦ : ∀ᶠ n in atTop, DifferentiableOn ℂ (Φ n ∘ exp) (strip 0 (L n)))
    (herror : ∀ᶠ n in atTop, ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L n - w.re →
      ‖Φ n (exp w) - a n‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L n - w.re)))) :
    ∀ᶠ n in atTop, ∃ (E : ConfAnnulus ℂ) (c : ℂ), c ≠ 0 ∧
      E.mod = ENNReal.ofReal ((L n - 6 * Real.log (L n) - 2) / (2 * π)) ∧
      ENNReal.ofReal ((L n / 2 - 2) / (2 * π)) ≤ E.mod ∧
      LiZhongQC.annulus (Real.exp (3 * Real.log (L n) + 2))
        (Real.exp (L n - 3 * Real.log (L n) - 2)) ⊆ E.e '' E.dom ∧
      E.e '' E.dom ⊆ LiZhongQC.annulus 1 (Real.exp (L n)) ∧
      ∀ ξ ∈ E.dom, Φ n (E.e ξ) / E.e ξ ^ 2 * deriv E.e ξ ^ 2 = c / ξ ^ 2 := by
  let K := 2 * C / m
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) hC) hm.le
  have hlog := hL.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 12 : ℝ) by norm_num))
  filter_upwards [hmass, hΦ, herror, hlog, hL.eventually (eventually_gt_atTop (Real.exp 1)),
    hL.eventually (eventually_gt_atTop (2 * π)), hL.eventually (eventually_gt_atTop (8 : ℝ)),
    hL.eventually (eventually_gt_atTop (8 * K))] with n hn hdn hen hlogn he hnπ hn8 hnK
  let ℓ := L n
  let T := 3 * Real.log ℓ
  have hℓ : 0 < ℓ := by change 0 < L n; linarith
  have hℓ₁ : 1 < ℓ := by change 1 < L n; linarith
  have hlog₁ : 1 < Real.log ℓ := (Real.lt_log_iff_exp_lt hℓ).2 he
  have hT₁ : 1 ≤ T := by dsimp [T]; linarith
  have hT₂ : 2 * T ≤ ℓ / 2 := by
    change ‖Real.log ℓ‖ ≤ (1 / 12 : ℝ) * ‖ℓ‖ at hlogn
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log ℓ), Real.norm_of_nonneg hℓ.le] at hlogn
    dsimp [T]
    linarith
  have hwidth : T + 4 < ℓ - T := by change (8 : ℝ) < ℓ at hn8; linarith
  let η := K / ℓ ^ 2
  have hη₀ : 0 ≤ η := div_nonneg hK (sq_nonneg _)
  have hη₁ : η ≤ 1 / 8 := by
    change K / ℓ ^ 2 ≤ 1 / 8
    apply (div_le_iff₀ (sq_pos_of_pos hℓ)).2
    have hsq : ℓ ≤ ℓ ^ 2 := by nlinarith [mul_nonneg hℓ.le (sub_nonneg.2 hℓ₁.le)]
    change 8 * K < ℓ at hnK
    linarith
  have hs : (4 * η) * (ℓ - T - T + 2 * π) < 1 := by
    have hge : ℓ - T - T + 2 * π ≤ 2 * ℓ := by
      change 2 * π < ℓ at hnπ
      linarith
    calc (4 * η) * (ℓ - T - T + 2 * π) ≤ (4 * η) * (2 * ℓ) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ = (8 * K) / ℓ := by dsimp [η]; field_simp <;> ring
      _ < 1 := (div_lt_one hℓ).2 hnK
  have ham : m / ℓ ≤ ‖a n‖ := by
    apply (div_le_iff₀ hℓ).2
    simpa only [mul_comm] using hn
  have ha : a n ≠ 0 := norm_pos_iff.1 ((div_pos hm hℓ).trans_le ham)
  have hTexp : Real.exp (-T) = (ℓ ^ 3)⁻¹ := by
    dsimp [T]
    rw [Real.exp_neg, show (3 : ℝ) * Real.log ℓ = (3 : ℕ) * Real.log ℓ by rfl,
      Real.exp_nat_mul, Real.exp_log hℓ]
  have hclose (w : ℂ) (hw : w ∈ strip T (ℓ - T)) : ‖Φ n (exp w) / a n - 1‖ ≤ η := by
    have h₁ : T < w.re := hw.1
    have h₂ : T < ℓ - w.re := by linarith [hw.2]
    have he₁ := Real.exp_le_exp.2 (show -w.re ≤ -T by linarith)
    have he₂ := Real.exp_le_exp.2 (show -(ℓ - w.re) ≤ -T by linarith)
    have hh := (hen w (hT₁.trans h₁.le) (hT₁.trans h₂.le)).trans
      (mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) hC)
    rw [hTexp] at hh
    have heq : Φ n (exp w) / a n - 1 = (Φ n (exp w) - a n) / a n := by
      rw [sub_div, div_self ha]
    rw [heq, norm_div]
    calc ‖Φ n (exp w) - a n‖ / ‖a n‖ ≤
        C * ((ℓ ^ 3)⁻¹ + (ℓ ^ 3)⁻¹) / ‖a n‖ := div_le_div_of_nonneg_right hh (norm_nonneg _)
      _ ≤ C * ((ℓ ^ 3)⁻¹ + (ℓ ^ 3)⁻¹) / (m / ℓ) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hm hℓ) ham
      _ = η := by dsimp [η, K]; field_simp <;> ring
  have hdn' : DifferentiableOn ℂ (Φ n ∘ exp) (strip T (ℓ - T)) :=
    hdn.mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨E, c, hc, hmod, hcen, hAnn, hcoeff⟩ :=
    exists_flat_cylinder_containing_central_annulus hwidth hη₀ hη₁ hs (Φ n) ha hdn' hclose
  have hEq : ℓ - T - T - 2 = ℓ - 6 * Real.log ℓ - 2 := by dsimp [T]; ring
  refine ⟨E, c, hc, by simpa only [hEq] using hmod, ?_, hcen, ?_, hcoeff⟩
  · rw [hmod]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := hAnn hz
    exact ⟨(Real.one_le_exp (by linarith)).trans_lt hz₁,
      hz₂.trans_le (Real.exp_le_exp.2 (by linarith))⟩

end Thurston
