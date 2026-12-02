module

public import Thurston.Levy.CollarEstimate
public import Thurston.Modulus.LengthArea
public import Mathlib.MeasureTheory.Integral.CircleAverage

@[expose] public section

/-! # The area bound `2πL|a| ≤ 1` for a collar (`thm:levy`; Option 3, Stage 7.3)

Manuscript: "The integral of `|φ|` on each circle is at least `2π|a|`, giving the second
[estimate]", namely `2πL|a| ≤ 1` for the constant Laurent coefficient `a` of a unit-area
differential on a collar of length `L`.

In the variable `ζ = e^w` the flat area element `|φ(w)| |dw|²` is `|f(ζ)|/|ζ|² dA` with
`f(ζ) = φ(log ζ)`.

**Theorem** (`two_pi_log_mul_norm_mean_le_area`). For `f` continuous on the closed annulus
`r ≤ |ζ| ≤ R`, holomorphic inside and measurable,
  `2π log(R/r) · |a| ≤ ∫_{r<|ζ|<R} |f(ζ)|/|ζ|² dA`,
where `a` is the circle mean of `f`. With `R/r = e^L` and unit total area, this is `2πL|a| ≤ 1`.

**Proof.** On every circle `|ζ| = ρ`, `a` is the circle average of `f` (`circleMean_eq`,
`Real.circleAverage_eq_circleIntegral`), so `2π|a| ≤ ∫ |f(ρe^{iθ})| dθ`
(`Real.norm_circleAverage_le_circleAverage_norm`). Integrate `dρ/ρ` in polar coordinates.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal Real

noncomputable section

namespace Thurston

variable {f : ℂ → ℂ} {r R : ℝ}

/-- On each circle, `2π|a| ≤ ∫ |f|`. -/
theorem ofReal_two_pi_norm_mean_le (h0 : 0 < r) (hrR : r < R)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z) {ρ : ℝ}
    (hρ : ρ ∈ Ioo r R) :
    ENNReal.ofReal (2 * π * ‖(2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ‖) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖f (Complex.polarCoord.symm (ρ, θ))‖ := by
  have hρ0 : 0 < ρ := h0.trans hρ.1
  -- the circle mean is the circle average on `|ζ| = ρ`
  have ha : (2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ = Real.circleAverage f 0 ρ := by
    rw [Real.circleAverage_eq_circleIntegral hρ0.ne', circleMean_eq h0 hρ.1.le hρ.2.le hc hd]
    simp [smul_eq_mul]
  have hfc : ContinuousOn f (sphere 0 ρ) := hc.mono (sphere_subset_annulus hρ.1.le hρ.2.le)
  have hgc : Continuous fun θ => ‖f (circleMap 0 ρ θ)‖ :=
    (hfc.comp_continuous (continuous_circleMap 0 ρ) fun θ => by
      simp [abs_of_pos hρ0]).norm
  -- `2π |a| ≤ ∫_0^{2π} |f(ρ e^{iθ})| dθ`
  have h1 : 2 * π * ‖Real.circleAverage f 0 ρ‖ ≤ ∫ θ in 0..2 * π, ‖f (circleMap 0 ρ θ)‖ := by
    have := Real.norm_circleAverage_le_circleAverage_norm (f := f) (c := 0) (R := ρ)
    conv_rhs at this => rw [Real.circleAverage_def, smul_eq_mul]
    have h2π : 0 < 2 * π := Real.two_pi_pos
    calc 2 * π * ‖Real.circleAverage f 0 ρ‖
        ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖f (circleMap 0 ρ θ)‖) := by gcongr
      _ = _ := by field_simp
  -- convert to a lintegral over `(-π, π)`
  have hint : IntegrableOn (fun θ => ‖f (circleMap 0 ρ θ)‖) (Ioc 0 (2 * π)) :=
    hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlin : ENNReal.ofReal (∫ θ in 0..2 * π, ‖f (circleMap 0 ρ θ)‖) =
      ∫⁻ θ in Ioo 0 (2 * π), ENNReal.ofReal ‖f (circleMap 0 ρ θ)‖ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ => norm_nonneg _),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hper : Function.Periodic (fun θ => ENNReal.ofReal ‖f (circleMap 0 ρ θ)‖) (2 * π) :=
    fun θ => by simp only [periodic_circleMap 0 ρ θ]
  rw [ha]
  calc ENNReal.ofReal (2 * π * ‖Real.circleAverage f 0 ρ‖)
      ≤ ENNReal.ofReal (∫ θ in 0..2 * π, ‖f (circleMap 0 ρ θ)‖) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖f (circleMap 0 ρ θ)‖ := by
        rw [hlin, LiZhongQC.lintegral_Ioo_two_pi_eq_Ioo_neg_pi _ hper]
    _ = _ := by simp only [LiZhongQC.polarCoord_symm_eq_circleMap]

/-- **The collar area bound.** -/
theorem two_pi_log_mul_norm_mean_le_area (h0 : 0 < r) (hrR : r < R) (hfm : Measurable f)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z) :
    ENNReal.ofReal (2 * π * ‖(2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ‖) *
        ENNReal.ofReal (Real.log (R / r)) ≤
      ∫⁻ z in LiZhongQC.annulus r R, ENNReal.ofReal (‖f z‖ / ‖z‖ ^ 2) := by
  set C := ENNReal.ofReal (2 * π * ‖(2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ‖) with hC
  set ρ' : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z‖ / ‖z‖) with hρ'
  have hρ'm : Measurable ρ' := (hfm.norm.div measurable_norm).ennreal_ofReal
  have hsplit : ∫⁻ z in LiZhongQC.annulus r R, ENNReal.ofReal (‖f z‖ / ‖z‖ ^ 2) =
      ∫⁻ z in LiZhongQC.annulus r R, ρ' z * ENNReal.ofReal (1 / ‖z‖) := by
    refine setLIntegral_congr_fun (LiZhongQC.isOpen_annulus r R).measurableSet fun z hz => ?_
    have hz0 : 0 < ‖z‖ := h0.trans hz.1
    rw [hρ', ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) hz0.le)]
    congr 1; field_simp
  rw [hsplit, LiZhongQC.lintegral_annulus_mul_inv_norm h0 hρ'm,
    ← LiZhongQC.lintegral_Ioo_ofReal_one_div h0 hrR, ← lintegral_const_mul _
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (1 / s))]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hs0 : 0 < s := h0.trans hs.1
  have hinner : ∫⁻ θ in Ioo (-π) π, ρ' (Complex.polarCoord.symm (s, θ)) =
      ENNReal.ofReal (1 / s) *
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖f (Complex.polarCoord.symm (s, θ))‖ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    have hn : ‖Complex.polarCoord.symm (s, θ)‖ = s := by
      rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos hs0]
    simp only [hρ']
    rw [hn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [hinner, mul_comm (ENNReal.ofReal (1 / s))]
  gcongr
  exact ofReal_two_pi_norm_mean_le h0 hrR hc hd hs

end Thurston
