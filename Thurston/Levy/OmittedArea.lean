module

public import Thurston.Levy.CollarArea
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # The omitted area in a collar (`thm:levy`; Option 3, Stage 7.3)

Manuscript: "Between the cylinder and the fixed end bands of width `T`, the omitted `q_t`-area is
`O(e^{-T}) + O((log L)/L)`"; for `δ = 0`, "the part at distance at least `T` from both ends has
area `O(e^{-T}) + o(1)`".

In the variable `ζ = e^w` on the collar `r < |ζ| < R` (so `L = log(R/r)` and `u = log(|ζ|/r)`),
the collar estimate `|φ - a| ≤ B(e^{-u} + e^{-(L-u)})` reads `|f(ζ) - a| ≤ B(r/|ζ| + |ζ|/R)`, and
the flat area element is `|f(ζ)|/|ζ|² dA`.

**Theorem** (`lintegral_annulus_le_of_collar`). If `|f(ζ) - a| ≤ B(r/|ζ| + |ζ|/R)` on the
subcollar `r₁ < |ζ| < r₂`, then
  `∫_{r₁<|ζ|<r₂} |f|/|ζ|² dA ≤ 2π (|a| log(r₂/r₁) + B (r/r₁ + r₂/R))`.
With `r₁ = r e^{T}` and `r₂ = R e^{-T}` the error term is `4πB e^{-T}`. The constant term is
`2π|a| · (length of the band)`. With `2πL|a| ≤ 1` (`two_pi_log_mul_norm_mean_le_area`) it is
at most `(band length)/L`: this is `O((log L)/L)` on the bands of length `3 log L`, and `o(1)` when
`2πL|a| → 0`.
-/

open MeasureTheory Metric Set Complex intervalIntegral
open scoped ENNReal Real Interval

noncomputable section

namespace Thurston

/-- The radial integral `∫_{r₁}^{r₂} (α/t + βr/t² + β/R) dt`. -/
theorem integral_collar_bound {α β r R r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    ∫ t in r₁..r₂, (α * t⁻¹ + β * r * t ^ (-2 : ℤ) + β / R) =
      α * Real.log (r₂ / r₁) + β * r * (r₁⁻¹ - r₂⁻¹) + β / R * (r₂ - r₁) := by
  have h₂ : 0 < r₂ := h₁.trans_le h12
  have h0 : (0 : ℝ) ∉ [[r₁, r₂]] := by
    rw [uIcc_of_le h12]; exact fun h => (lt_irrefl 0) (h₁.trans_le h.1)
  have hi1 : IntervalIntegrable (fun t : ℝ => α * t⁻¹) volume r₁ r₂ :=
    (intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rintro rfl; exact h0 hx) continuousOn_id).const_mul α
  have hi2 : IntervalIntegrable (fun t : ℝ => β * r * t ^ (-2 : ℤ)) volume r₁ r₂ :=
    ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0))).const_mul (β * r)
  rw [integral_add (hi1.add hi2) intervalIntegrable_const, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_inv_of_pos h₁ h₂,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩), intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  simp only [zpow_neg, zpow_one]
  ring

/-- **The omitted area in a collar.** -/
theorem lintegral_annulus_le_of_collar {f : ℂ → ℂ} {a : ℂ}
    {B r R r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : r ≤ r₁) (h12 : r₁ < r₂) (hB : 0 ≤ B) (hR : 0 < R)
    (hf : ∀ z ∈ LiZhongQC.annulus r₁ r₂, ‖f z - a‖ ≤ B * (r / ‖z‖ + ‖z‖ / R)) :
    ∫⁻ z in LiZhongQC.annulus r₁ r₂, ENNReal.ofReal (‖f z‖ / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (2 * π * (‖a‖ * Real.log (r₂ / r₁) + B * (r / r₁ + r₂ / R))) := by
  have h₁ : 0 < r₁ := hr.trans_le hr₁
  -- the radial majorant `h t = (|a| + B(r/t + t/R))/t`
  set h : ℝ → ℝ := fun t => ‖a‖ * t⁻¹ + B * r * t ^ (-2 : ℤ) + B / R with hh
  set ρ' : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (h ‖z‖) with hρ'
  have hρ'm : Measurable ρ' := by
    simp only [hρ', hh]; fun_prop
  have hstep1 : ∫⁻ z in LiZhongQC.annulus r₁ r₂, ENNReal.ofReal (‖f z‖ / ‖z‖ ^ 2) ≤
      ∫⁻ z in LiZhongQC.annulus r₁ r₂, ρ' z * ENNReal.ofReal (1 / ‖z‖) := by
    refine setLIntegral_mono' (LiZhongQC.isOpen_annulus r₁ r₂).measurableSet fun z hz => ?_
    have hz0 : 0 < ‖z‖ := h₁.trans hz.1
    have hhz : 0 ≤ h ‖z‖ := by simp only [hh]; positivity
    rw [hρ', ← ENNReal.ofReal_mul hhz]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfz : ‖f z‖ ≤ ‖a‖ + B * (r / ‖z‖ + ‖z‖ / R) := by
      have := norm_le_insert' (f z) a
      linarith [hf z hz, norm_sub_rev (f z) a]
    have : h ‖z‖ * (1 / ‖z‖) = (‖a‖ + B * (r / ‖z‖ + ‖z‖ / R)) / ‖z‖ ^ 2 := by
      simp only [hh, zpow_neg, zpow_two]; field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right hfz (by positivity)
  refine hstep1.trans ?_
  rw [LiZhongQC.lintegral_annulus_mul_inv_norm h₁ hρ'm]
  have hinner : ∀ s ∈ Ioo r₁ r₂, ∫⁻ θ in Ioo (-π) π, ρ' (Complex.polarCoord.symm (s, θ)) =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (h s) := fun s hs => by
    have hs0 : 0 < s := h₁.trans hs.1
    have hn : ∀ θ, ‖Complex.polarCoord.symm (s, θ)‖ = s := fun θ => by
      rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos hs0]
    simp only [hρ', hn, setLIntegral_const, Real.volume_Ioo]
    rw [mul_comm]; congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_const_mul _
    (by simp only [hh]; fun_prop)]
  -- the radial integral
  have hcont : ContinuousOn h (Icc r₁ r₂) := by
    intro t ht
    have ht0 : t ≠ 0 := (h₁.trans_le ht.1).ne'
    simp only [hh]
    exact ((continuousAt_const.mul (continuousAt_inv₀ ht0)).add
      (continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl ht0)))).add
      continuousAt_const |>.continuousWithinAt
  have hint : IntegrableOn h (Ioo r₁ r₂) := (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : ∀ t ∈ Ioo r₁ r₂, 0 ≤ h t := fun t ht => by
    have := h₁.trans ht.1; simp only [hh]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hnn)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hII : ∫ t in Ioo r₁ r₂, h t = ∫ t in r₁..r₂, h t := by
    rw [intervalIntegral.integral_of_le h12.le, integral_Ioc_eq_integral_Ioo]
  rw [hII, integral_collar_bound h₁ h12.le]
  have h₂ : 0 < r₂ := h₁.trans h12
  have e1 : B * r * (r₁⁻¹ - r₂⁻¹) ≤ B * (r / r₁) := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.2 h₂.le)) (by positivity)
  have e2 : B / R * (r₂ - r₁) ≤ B * (r₂ / R) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hR.le) hB
  have : 0 ≤ 2 * π := by positivity
  nlinarith

/-- **The omitted area, in band coordinates.** On the band `T₁ < u < L - T₂` of the collar
`r < |ζ| < R` (that is `r e^{T₁} < |ζ| < R e^{-T₂}`), the flat area is at most
`2π (|a| · (band length) + B (e^{-T₁} + e^{-T₂}))`. -/
theorem lintegral_band_le_of_collar {f : ℂ → ℂ} {a : ℂ} {B r R T₁ T₂ : ℝ} (hr : 0 < r)
    (hT₁ : 0 ≤ T₁) (hlt : r * Real.exp T₁ < R * Real.exp (-T₂)) (hB : 0 ≤ B) (hR : 0 < R)
    (hf : ∀ z ∈ LiZhongQC.annulus (r * Real.exp T₁) (R * Real.exp (-T₂)),
      ‖f z - a‖ ≤ B * (r / ‖z‖ + ‖z‖ / R)) :
    ∫⁻ z in LiZhongQC.annulus (r * Real.exp T₁) (R * Real.exp (-T₂)),
        ENNReal.ofReal (‖f z‖ / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (2 * π * (‖a‖ * Real.log (R * Real.exp (-T₂) / (r * Real.exp T₁)) +
        B * (Real.exp (-T₁) + Real.exp (-T₂)))) := by
  have hr₁ : r ≤ r * Real.exp T₁ := le_mul_of_one_le_right hr.le (Real.one_le_exp hT₁)
  have h := lintegral_annulus_le_of_collar hr hr₁ hlt hB hR hf
  have e1 : r / (r * Real.exp T₁) = Real.exp (-T₁) := by
    rw [Real.exp_neg]; field_simp
  have e2 : R * Real.exp (-T₂) / R = Real.exp (-T₂) := by field_simp
  rwa [e1, e2] at h
