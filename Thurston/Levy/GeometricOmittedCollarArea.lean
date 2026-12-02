module

public import Thurston.Levy.OmittedArea
public import Thurston.Levy.LogarithmicCollar

@[expose] public section

/-! # Quantitative omitted area for the actual round plumbing collars -/

open Complex Set MeasureTheory
open scoped Real ENNReal

noncomputable section

namespace Thurston

/-- Integrating the logarithmic collar bound between any two buffered
vertical coordinates gives a constant-mode width term and two end errors. -/
theorem lintegral_logarithmic_collar_band_le {Φ : ℂ → ℂ} {a : ℂ}
    {L C u v : ℝ} (hC : 0 ≤ C) (hu : 1 ≤ u) (hv : 1 ≤ L - v) (huv : u < v)
    (herror : ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L - w.re →
      ‖Φ (exp w) - a‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L - w.re)))) :
    (∫⁻ z in LiZhongQC.annulus (Real.exp u) (Real.exp v),
      ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * π * (‖a‖ * (v - u) + C * (Real.exp (-u) + Real.exp (-(L - v))))) := by
  have hs₁ : 1 * Real.exp u = Real.exp u := one_mul _
  have hs₂ : Real.exp L * Real.exp (-(L - v)) = Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := lintegral_band_le_of_collar (f := Φ) (a := a) (B := C) (r := 1)
    (R := Real.exp L) (T₁ := u) (T₂ := L - v) one_pos
    (by linarith) (by rw [hs₁, hs₂]; exact Real.exp_lt_exp.2 huv) hC (Real.exp_pos _)
    (by
      rw [hs₁, hs₂]
      intro z hz
      have hn : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
      have hw₁ : u < (log z).re := by
        rw [log_re, Real.lt_log_iff_exp_lt hn]
        exact hz.1
      have hw₂ : (log z).re < v := by
        rw [log_re, Real.log_lt_iff_lt_exp hn]
        exact hz.2
      have hh := herror (log z) (hu.trans hw₁.le) (by linarith)
      rw [exp_log (norm_pos_iff.1 hn), log_re, Real.exp_neg, Real.exp_log hn,
        neg_sub, Real.exp_sub, Real.exp_log hn] at hh
      simpa only [one_div] using hh)
  rwa [hs₁, hs₂, ← Real.exp_sub, Real.log_exp] at h

/-- If the constant mode vanishes in the limit, the area between the
two fixed end bands is governed by the exponentially small end error. -/
theorem lintegral_middle_collar_le {Φ : ℂ → ℂ} {a : ℂ}
    {L C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T) (hL : 2 * T < L)
    (herror : ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L - w.re →
      ‖Φ (exp w) - a‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L - w.re)))) :
    (∫⁻ z in LiZhongQC.annulus (Real.exp T) (Real.exp (L - T)),
      ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * π * (‖a‖ * (L - 2 * T) + 2 * C * Real.exp (-T))) := by
  have h := lintegral_logarithmic_collar_band_le hC hT (show 1 ≤ L - (L - T) by linarith)
    (show T < L - T by linarith) herror
  rw [show L - T - T = L - 2 * T by ring, show L - (L - T) = T by ring] at h
  convert h using 3
  ring

/-- If the actual flat cylinder contains the central subannulus, the
remaining area away from the fixed end bands is bounded by the two
shorter bands. The extra unit in `V` allows the bound on their open sets. -/
theorem lintegral_collar_sdiff_central_cylinder_le
    {Φ : ℂ → ℂ} {a : ℂ} {L C T V : ℝ} (hC : 0 ≤ C)
    (hT : 1 ≤ T) (hTV : T < V) (hVL : 2 * V < L)
    (herror : ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L - w.re →
      ‖Φ (exp w) - a‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L - w.re))))
    {S : Set ℂ}
    (hcen : LiZhongQC.annulus (Real.exp (V - 1)) (Real.exp (L - (V - 1))) ⊆ S) :
    (∫⁻ z in LiZhongQC.annulus (Real.exp T) (Real.exp (L - T)) \ S,
      ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (4 * π * (‖a‖ * (V - T) + C * (Real.exp (-T) + Real.exp (-(L - V))))) := by
  let B₁ := LiZhongQC.annulus (Real.exp T) (Real.exp V)
  let B₂ := LiZhongQC.annulus (Real.exp (L - V)) (Real.exp (L - T))
  have hsubset : LiZhongQC.annulus (Real.exp T) (Real.exp (L - T)) \ S ⊆ B₁ ∪ B₂ := by
    intro z hz
    by_cases h : ‖z‖ < Real.exp V
    · exact Or.inl ⟨hz.1.1, h⟩
    · right
      refine ⟨?_, hz.1.2⟩
      by_contra! hh
      apply hz.2
      exact hcen ⟨(Real.exp_lt_exp.2 (by linarith : V - 1 < V)).trans_le (le_of_not_gt h),
        hh.trans_lt (Real.exp_lt_exp.2 (by linarith))⟩
  let b := 2 * π * (‖a‖ * (V - T) + C * (Real.exp (-T) + Real.exp (-(L - V))))
  have h₁ : (∫⁻ z in B₁, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤ ENNReal.ofReal b :=
    lintegral_logarithmic_collar_band_le hC hT (by linarith) hTV herror
  have h₂ : (∫⁻ z in B₂, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) ≤ ENNReal.ofReal b := by
    have h := lintegral_logarithmic_collar_band_le hC (show 1 ≤ L - V by linarith)
      (show 1 ≤ L - (L - T) by linarith) (show L - V < L - T by linarith) herror
    rw [show L - T - (L - V) = V - T by ring, show L - (L - T) = T by ring] at h
    simpa only [B₂, b, add_comm (Real.exp (-(L - V))) (Real.exp (-T))] using h
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  calc _ ≤ ∫⁻ z in B₁ ∪ B₂, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2) := lintegral_mono_set hsubset
    _ ≤ (∫⁻ z in B₁, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2)) +
        ∫⁻ z in B₂, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal b + ENNReal.ofReal b := add_le_add h₁ h₂
    _ = _ := by rw [← ENNReal.ofReal_add hb hb]; congr 1; dsimp [b]; ring

end Thurston
