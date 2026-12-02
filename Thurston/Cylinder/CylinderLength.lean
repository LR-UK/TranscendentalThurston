module

public import Thurston.Cylinder.TeichStretch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-! # The transfer rule `eq:cylinder-length` (Stage 5.2)

In the flat coordinate `z = x + iy` of the regular covering locus `V`, the relative marking from
`Y = σ^k X_0` to `Y_t = σ^k X_t` is the affine stretch `z_t = unstretch t z = e^t x + i e^{-t} y`.
A reference length element `h(z)|dz|` is transferred to `e^t h(z) |dz_t|` on `Y_t`. Expressed on
`Y`, a tangent vector `v` gets length `h(z) · stretchLen t v`, where

  `stretchLen t v = e^t ‖unstretch t v‖ = √(e^{4t} (Re v)² + (Im v)²)`   (`eq:cylinder-length`).

* `stretchLen_eq`: the formula above.
* `norm_le_stretchLen`: for `t ≥ 0` the new length dominates the original one.
* `stretchLen_of_re_eq_zero`: vertical lengths are preserved.
* `exp_two_mul_abs_re_le_stretchLen`: horizontal variation is penalised by `e^{2t}`.
* `measurePreserving_unstretch`, `lintegral_transfer`: the stretch preserves Lebesgue measure,
  so the transferred density has area `e^{2t} ∫ h²` on `V`. The stated rule on the exterior `E`
  is conformal transfer, which preserves area by definition.
* `lintegral_cylinder_density`, `cylinder_leaf_length`: the density `1/ℓ_D` on a cylinder of width
  `w`, in coordinates `[0, ℓ_D] × (0, w)`, has area `w/ℓ_D = Mod(D)`. Each closed leaf has length one.
-/

open Set MeasureTheory Complex
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The transferred length of a tangent vector, expressed on `Y`. -/
def stretchLen (t : ℝ) (v : ℂ) : ℝ := Real.exp t * ‖unstretch t v‖

/-- **`eq:cylinder-length`.** -/
theorem stretchLen_eq (t : ℝ) (v : ℂ) :
    stretchLen t v = Real.sqrt (Real.exp (4 * t) * v.re ^ 2 + v.im ^ 2) := by
  have hnn : 0 ≤ stretchLen t v := mul_nonneg (Real.exp_pos t).le (norm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [stretchLen, mul_pow, Complex.sq_norm, Complex.normSq_apply, unstretch_re, unstretch_im]
  have h1 : Real.exp t ^ 2 * Real.exp t ^ 2 = Real.exp (4 * t) := by
    rw [← pow_add, ← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp t * Real.exp (-t) = 1 := exp_mul_exp_neg t
  linear_combination v.re ^ 2 * h1 + v.im ^ 2 * (Real.exp t * Real.exp (-t) + 1) * h2

/-- The new length dominates the original one (`t ≥ 0`). -/
theorem norm_le_stretchLen {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : ‖v‖ ≤ stretchLen t v := by
  rw [stretchLen_eq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  have : 1 ≤ Real.exp (4 * t) := Real.one_le_exp (by linarith)
  nlinarith [sq_nonneg v.re]

/-- Vertical lengths are preserved. -/
theorem stretchLen_of_re_eq_zero (t : ℝ) {v : ℂ} (hv : v.re = 0) : stretchLen t v = ‖v‖ := by
  rw [stretchLen_eq, Complex.norm_eq_sqrt_sq_add_sq, hv]; ring_nf

/-- Horizontal variation is penalised by `e^{2t}`. -/
theorem exp_two_mul_abs_re_le_stretchLen (t : ℝ) (v : ℂ) :
    Real.exp (2 * t) * |v.re| ≤ stretchLen t v := by
  rw [stretchLen_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have : (Real.exp (2 * t) * |v.re|) ^ 2 = Real.exp (4 * t) * v.re ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; ring_nf
  rw [this]; nlinarith [sq_nonneg v.im]

/-- **The affine stretch preserves Lebesgue measure.** -/
theorem measurePreserving_unstretch (t : ℝ) :
    MeasurePreserving (unstretch t) volume volume := by
  have hm : Measurable (unstretch t) := (continuous_unstretch t).measurable
  refine ⟨hm, ?_⟩
  set f : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x => Real.exp t * x) (fun y => Real.exp (-t) * y)
  have hf : Measurable f := (measurable_const_mul _).prodMap (measurable_const_mul _)
  have e : unstretch t = measurableEquivRealProd.symm ∘ f ∘ measurableEquivRealProd := by
    funext z; apply Complex.ext <;> simp [f, unstretch, measurableEquivRealProd]
  have hprod : Measure.map f (volume : Measure (ℝ × ℝ)) = volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_const_mul _)
      (measurable_const_mul _), Real.map_volume_mul_left (Real.exp_pos t).ne',
      Real.map_volume_mul_left (Real.exp_pos (-t)).ne', Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_pos (inv_pos.2 (Real.exp_pos _)), abs_of_pos (inv_pos.2 (Real.exp_pos _)),
      ← mul_inv, ← Real.exp_add, add_neg_cancel, Real.exp_zero, inv_one, ENNReal.ofReal_one,
      one_smul]
  have h1 := volume_preserving_equiv_real_prod
  rw [e, ← Measure.map_map (measurableEquivRealProd.symm.measurable)
    (hf.comp measurableEquivRealProd.measurable), ← Measure.map_map hf
    measurableEquivRealProd.measurable, h1.map_eq, hprod]
  exact (volume_preserving_equiv_real_prod.symm _).map_eq

/-- **The transferred density has area `e^{2t} ∫ h²`.** The density on `Y_t` is
`e^t h(z)` in the coordinate `z_t = unstretch t z`. -/
theorem lintegral_transfer (t : ℝ) (h : ℂ → ℝ≥0∞) (hm : Measurable h) {U : Set ℂ}
    (hU : MeasurableSet U) :
    ∫⁻ z in U, (ENNReal.ofReal (Real.exp t) * h z) ^ 2 =
      ENNReal.ofReal (Real.exp (2 * t)) * ∫⁻ z in U, h z ^ 2 := by
  rw [← lintegral_const_mul _ (hm.pow_const 2)]
  refine lintegral_congr fun z => ?_
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos t).le, ← Real.exp_nat_mul]
  norm_num

/-- **The cylinder density `1/ℓ` has area `w/ℓ`**: on `[0, ℓ] × (0, w)`. -/
theorem lintegral_cylinder_density {ℓ w : ℝ} (hℓ : 0 < ℓ) (hw : 0 < w) :
    ∫⁻ z in {z : ℂ | z.re ∈ Ioo 0 ℓ ∧ z.im ∈ Ioo 0 w}, ENNReal.ofReal (1 / ℓ) ^ 2 =
      ENNReal.ofReal (w / ℓ) := by
  rw [setLIntegral_const]
  have hvol : volume {z : ℂ | z.re ∈ Ioo 0 ℓ ∧ z.im ∈ Ioo 0 w} = ENNReal.ofReal (ℓ * w) := by
    have : {z : ℂ | z.re ∈ Ioo 0 ℓ ∧ z.im ∈ Ioo 0 w} =
        measurableEquivRealProd ⁻¹' (Ioo 0 ℓ ×ˢ Ioo 0 w) := by
      ext z; simp [measurableEquivRealProd]
    rw [this, volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul hℓ.le]
  rw [hvol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Each closed leaf of the cylinder has length one** in the density `1/ℓ`. -/
theorem cylinder_leaf_length {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ _ in Ioo (0 : ℝ) ℓ, ENNReal.ofReal (1 / ℓ) = 1 := by
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    one_div, inv_mul_cancel₀ hℓ.ne', ENNReal.ofReal_one]

end Thurston
