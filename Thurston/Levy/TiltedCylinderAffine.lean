module

public import Thurston.Cylinder.TeichStretch
public import Thurston.Levy.ThinCylinder

@[expose] public section

/-! # Area-preserving stretches of a cylinder with a tilted core -/

open Set Complex
noncomputable section
namespace Thurston

/-- Straighten the image of a strip with natural coordinate multiplier c
by complex division by the image of its unit core vector. -/
def straightenStretchedStrip (t : ℝ) (c z : ℂ) : ℂ :=
  unstretch t (c * z) / unstretch t c

/-- The ratio of squared lengths of the original unit core vector and
its image. This is the change in the height after normalizing the period. -/
def stretchedStripHeightFactor (t : ℝ) (c : ℂ) : ℝ :=
  Complex.normSq c / Complex.normSq (unstretch t c)

theorem unstretch_neg_unstretch (t : ℝ) (z : ℂ) : unstretch (-t) (unstretch t z) = z := by
  apply Complex.ext
  · simp only [unstretch_re]
    rw [← mul_assoc, mul_comm (Real.exp (-t)) (Real.exp t), exp_mul_exp_neg, one_mul]
  · simp only [unstretch_im, neg_neg]
    rw [← mul_assoc, exp_mul_exp_neg, one_mul]

theorem unstretch_ne_zero {t : ℝ} {z : ℂ} (hz : z ≠ 0) : unstretch t z ≠ 0 := by
  intro he
  apply hz
  have h := congrArg (unstretch (-t)) he
  rwa [unstretch_neg_unstretch, show unstretch (-t) 0 = 0 by apply Complex.ext <;> simp] at h

theorem stretchedStripHeightFactor_pos {t : ℝ} {c : ℂ} (hc : c ≠ 0) :
    0 < stretchedStripHeightFactor t c :=
  div_pos (Complex.normSq_pos.2 hc) (Complex.normSq_pos.2 (unstretch_ne_zero hc))

/-- The normalized stretched strip has the stated height and
preserves the real period. -/
theorem straightenStretchedStrip_im (t : ℝ) (c z : ℂ) :
    (straightenStretchedStrip t c z).im = stretchedStripHeightFactor t c * z.im := by
  unfold straightenStretchedStrip stretchedStripHeightFactor
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  simp only [unstretch_re, unstretch_im, Complex.mul_re, Complex.mul_im]
  rw [show Real.exp t * (c.re * z.re - c.im * z.im) *
        (-(Real.exp (-t) * c.im) / Complex.normSq (unstretch t c)) +
      Real.exp (-t) * (c.re * z.im + c.im * z.re) *
        (Real.exp t * c.re / Complex.normSq (unstretch t c)) =
      ((Real.exp t * Real.exp (-t)) * ((c.re * c.re + c.im * c.im) * z.im)) /
        Complex.normSq (unstretch t c) by ring]
  rw [exp_mul_exp_neg, one_mul, Complex.normSq_apply c]
  ring

/-- Translation by a real number survives the straightening. -/
theorem straightenStretchedStrip_add_real {t : ℝ} {c : ℂ} (hc : c ≠ 0) (z : ℂ) (a : ℝ) :
    straightenStretchedStrip t c (z + a) = straightenStretchedStrip t c z + a := by
  have h : unstretch t (c * (z + a)) = unstretch t (c * z) + unstretch t c * (a : ℂ) := by
    apply Complex.ext <;>
      simp only [mul_add, add_re, add_im, mul_re, mul_im, unstretch_re, unstretch_im,
        ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero, zero_add] <;> ring
  rw [straightenStretchedStrip, h, add_div, straightenStretchedStrip, mul_comm (unstretch t c),
    mul_div_cancel_right₀ _ (unstretch_ne_zero hc)]

/-- The normalized affine changes are continuous inverses. -/
def straightenStretchedStripHomeomorph (t : ℝ) {c : ℂ} (hc : c ≠ 0) : ℂ ≃ₜ ℂ :=
  { toFun := straightenStretchedStrip t c
    invFun := fun z => unstretch (-t) (unstretch t c * z) / c
    left_inv := fun z => by
      change unstretch (-t) (unstretch t c * (unstretch t (c * z) / unstretch t c)) / c = z
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (unstretch_ne_zero hc), unstretch_neg_unstretch,
        mul_div_cancel_left₀ _ hc]
    right_inv := fun z => by
      change unstretch t (c * (unstretch (-t) (unstretch t c * z) / c)) / unstretch t c = z
      have hInv (z : ℂ) : unstretch t (unstretch (-t) z) = z := by
        simpa only [neg_neg] using unstretch_neg_unstretch (-t) z
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc, hInv,
        mul_div_cancel_left₀ _ (unstretch_ne_zero hc)]
    continuous_toFun := (continuous_unstretch t).comp (continuous_const.mul continuous_id) |>.div_const _
    continuous_invFun := (continuous_unstretch (-t)).comp (continuous_const.mul continuous_id) |>.div_const _ }

/-- The actual straightening carries the original strip onto the strip
of the predicted height. -/
theorem straightenStretchedStrip_image_flatStrip (t : ℝ) {c : ℂ} (hc : c ≠ 0) (w : ℝ) :
    straightenStretchedStrip t c '' flatStrip w = flatStrip (stretchedStripHeightFactor t c * w) := by
  let e := straightenStretchedStripHomeomorph t hc
  have hf : 0 < stretchedStripHeightFactor t c := stretchedStripHeightFactor_pos hc
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 < (straightenStretchedStrip t c z).im ∧
      (straightenStretchedStrip t c z).im < stretchedStripHeightFactor t c * w
    rw [straightenStretchedStrip_im]
    exact ⟨mul_pos hf hz.1, mul_lt_mul_of_pos_left hz.2 hf⟩
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have he : straightenStretchedStrip t c (e.symm y) = y := e.apply_symm_apply y
    change 0 < y.im ∧ y.im < stretchedStripHeightFactor t c * w at hy
    rw [← he, straightenStretchedStrip_im] at hy
    refine ⟨pos_of_mul_pos_right hy.1 hf.le, lt_of_not_ge fun hn => ?_⟩
    exact hy.2.not_ge (mul_le_mul_of_nonneg_left hn hf.le)

/-- For circumference ℓ and height w in the strip coordinate, the
stretched modulus is the original physical area divided by the
squared length of the stretched core vector. -/
theorem stretchedStrip_modulus_eq_tiltedMod (t : ℝ) {c : ℂ} (hc : c ≠ 0)
    {w ℓ : ℝ} (hℓ : 0 < ℓ) :
    stretchedStripHeightFactor t c * w / ℓ =
      tiltedMod (Complex.normSq c * (w * ℓ)) (ℓ * c.re) (ℓ * c.im) t := by
  have hnorm : Complex.normSq (unstretch t c) ≠ 0 := (Complex.normSq_pos.2 (unstretch_ne_zero hc)).ne'
  have hden : Complex.normSq (unstretch t c) =
      Real.exp (2 * t) * c.re ^ 2 + Real.exp (-(2 * t)) * c.im ^ 2 := by
    have hpos : Real.exp (2 * t) = Real.exp t ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    have hneg : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    rw [Complex.normSq_apply, hpos, hneg]
    simp only [unstretch_re, unstretch_im]
    ring
  have hden' : Real.exp (2 * t) * (ℓ * c.re) ^ 2 + Real.exp (-(2 * t)) * (ℓ * c.im) ^ 2 =
      ℓ ^ 2 * Complex.normSq (unstretch t c) := by rw [hden]; ring
  rw [tiltedMod, hden', stretchedStripHeightFactor]
  field_simp [hℓ.ne', hnorm]
  <;> ring

end Thurston
