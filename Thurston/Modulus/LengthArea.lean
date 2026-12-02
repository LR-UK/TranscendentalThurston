module

public import LiZhongQC.Ch01.S04_ModulusExtremalLength
public import LiZhongQC.Lemmas.Caratheodory

@[expose] public section

/-! # The length–area inequality on a round annulus (cylinder argument, upper bound)

`Cylinder-implies-Thurston-obstruction.md`: "Write an embedded annulus of modulus `m` as
`(0,m) × (ℝ/ℤ)`. If almost every one of its parallel circles has length at least `L` in a conformal
test metric, then the metric has area at least `m L²`."

**Theorem** (`lengthArea_annulus`). Let `ρ ≥ 0` be measurable on `ℂ`. Suppose that for almost
every `r ∈ (r₁, r₂)` the circle `|z| = r` has `ρ`-length `r ∫_{-π}^{π} ρ(re^{iθ}) dθ ≥ L`. Then
  `(log(r₂/r₁) / 2π) · L² ≤ ∬_{r₁<|z|<r₂} ρ²`.

The modulus convention is height over circumference, as in `confMod`.

**Proof.** By Cauchy–Schwarz on each circle, `L² ≤ r² · 2π ∫ ρ² dθ`. Divide by `r`, integrate
`dr/r`, and use polar coordinates `dA = r dr dθ`.
-/

open Set MeasureTheory LiZhongQC
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- **Length–area inequality** on a round annulus. -/
theorem lengthArea_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) {L : ℝ≥0∞}
    (hL : ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)),
      L ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ))) :
    ENNReal.ofReal (Real.log (r₂ / r₁) / (2 * π)) * L ^ 2 ≤
      ∫⁻ z in annulus r₁ r₂, ρ z ^ 2 := by
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * π) with hc
  have hc0 : c ≠ 0 := by simp [hc, Real.pi_pos]
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the area in polar coordinates
  set ρ' : ℂ → ℝ≥0∞ := fun z => ρ z ^ 2 * ENNReal.ofReal ‖z‖ with hρ'
  have hρ'm : Measurable ρ' := (hρ.pow_const 2).mul (measurable_norm.ennreal_ofReal)
  have harea : ∫⁻ z in annulus r₁ r₂, ρ z ^ 2 =
      ∫⁻ r in Ioo r₁ r₂, ∫⁻ θ in Ioo (-π) π, ρ' (Complex.polarCoord.symm (r, θ)) := by
    rw [← lintegral_annulus_mul_inv_norm h₁ hρ'm]
    refine setLIntegral_congr_fun (isOpen_annulus r₁ r₂).measurableSet fun z hz => ?_
    have hz0 : 0 < ‖z‖ := h₁.trans hz.1
    simp only [hρ', mul_assoc, ← ENNReal.ofReal_mul hz0.le, mul_one_div_cancel hz0.ne',
      ENNReal.ofReal_one, mul_one]
  -- the pointwise estimate on circles
  have hθm : ∀ r : ℝ, Measurable fun θ : ℝ => ρ (Complex.polarCoord.symm (r, θ)) := fun r =>
    hρ.comp (continuous_complex_polarCoord_symm.comp
      (continuous_const.prodMk continuous_id)).measurable
  have hvol : volume (Ioo (-π) π) = c := by
    rw [Real.volume_Ioo, hc]; ring_nf
  have hpt : ∀ᵐ r ∂(volume.restrict (Ioo r₁ r₂)), L ^ 2 * ENNReal.ofReal (1 / r) ≤
      c * ∫⁻ θ in Ioo (-π) π, ρ' (Complex.polarCoord.symm (r, θ)) := by
    filter_upwards [hL, ae_restrict_mem measurableSet_Ioo] with r hr hrI
    have hr0 : 0 < r := h₁.trans hrI.1
    set I := ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ))
    set J := ∫⁻ θ in Ioo (-π) π, ρ (Complex.polarCoord.symm (r, θ)) ^ 2
    have hCS : I ^ 2 ≤ c * J := by
      have h := sq_lintegral_le_measure_univ_mul_lintegral_sq (volume.restrict (Ioo (-π) π))
        (hθm r).aemeasurable
      rwa [Measure.restrict_apply_univ, hvol] at h
    have hρ'r : ∫⁻ θ in Ioo (-π) π, ρ' (Complex.polarCoord.symm (r, θ)) =
        J * ENNReal.ofReal r := by
      rw [← lintegral_mul_const _ ((hθm r).pow_const 2)]
      refine lintegral_congr fun θ => ?_
      simp only [hρ', polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos hr0]
    rw [hρ'r]
    calc L ^ 2 * ENNReal.ofReal (1 / r) ≤ (ENNReal.ofReal r * I) ^ 2 * ENNReal.ofReal (1 / r) := by
          gcongr
      _ = ENNReal.ofReal r * I ^ 2 * (ENNReal.ofReal r * ENNReal.ofReal (1 / r)) := by ring
      _ = ENNReal.ofReal r * I ^ 2 := by
          rw [← ENNReal.ofReal_mul hr0.le, mul_one_div_cancel hr0.ne', ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal r * (c * J) := by gcongr
      _ = c * (J * ENNReal.ofReal r) := by ring
  -- integrate over `r`
  have hint : L ^ 2 * ENNReal.ofReal (Real.log (r₂ / r₁)) ≤ c * ∫⁻ z in annulus r₁ r₂, ρ z ^ 2 := by
    have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (1 / r) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    rw [← lintegral_Ioo_ofReal_one_div h₁ h₂, ← lintegral_const_mul _ hmeas, harea,
      ← lintegral_const_mul' _ _ hctop]
    exact lintegral_mono_ae hpt
  have hlog : ENNReal.ofReal (Real.log (r₂ / r₁) / (2 * π)) =
      ENNReal.ofReal (Real.log (r₂ / r₁)) / c := by
    rw [hc, ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  rw [hlog]
  rw [mul_comm, ← mul_div_assoc]
  exact ENNReal.div_le_of_le_mul (by rw [mul_comm _ c]; exact hint)

end Thurston
