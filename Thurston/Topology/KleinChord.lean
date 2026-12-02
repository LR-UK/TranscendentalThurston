module

public import Thurston.Topology.KleinDisc
public import Thurston.Topology.DeckBoundary
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-! # Intersecting a line with the open unit disc -/

open Set Metric Complex ComplexConjugate

namespace Thurston

private theorem normSq_add_real_mul_sub_of_unit {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    Complex.normSq (a + (t : ℂ) * (b - a)) =
      1 + t * (t - 1) * Complex.normSq (b - a) := by
  have ha' := normSq_eq_one_of_norm ha
  have hb' := normSq_eq_one_of_norm hb
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    sub_re, sub_im, zero_mul, add_zero, sub_zero] at ha' hb' ⊢
  linear_combination (1 - t) * ha' + t * hb'

/-- A point of the open disc on the line through two distinct unit points
lies strictly between them. -/
theorem mem_openSegment_of_collinear_unit_points {a b y : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hy : ‖y‖ < 1)
    (hline : ((y - a) / (b - a)).im = 0) : y ∈ openSegment ℝ a b := by
  let t := ((y - a) / (b - a)).re
  have ht : (t : ℂ) = (y - a) / (b - a) := Complex.ext rfl hline.symm
  have he : y = a + (t : ℂ) * (b - a) := by
    rw [ht, div_mul_cancel₀ _ (sub_ne_zero.2 hab.symm)]
    ring
  have hnorm := he.symm ▸ normSq_add_real_mul_sub_of_unit ha hb t
  have hy' : Complex.normSq y < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg y]
  have hd : 0 < Complex.normSq (b - a) := by
    rw [← Complex.sq_norm]
    exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hab.symm))
  have hneg : t * (t - 1) < 0 := by
    by_contra! h
    have hprod := mul_nonneg h hd.le
    linarith
  have hmem : t ∈ Ioo (0 : ℝ) 1 := by
    rcases mul_neg_iff.1 hneg with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨h₀, sub_neg.1 h₁⟩
    · exfalso
      linarith
  have hm := lineMap_mem_openSegment ℝ a b hmem
  rwa [AffineMap.lineMap_apply_module', Complex.real_smul, add_comm _ a, ← he] at hm

/-- A real affine equation with nonzero linear part determines the
chord joining any two distinct unit points that satisfy it. -/
theorem mem_openSegment_of_real_line {a b y : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hy : ‖y‖ < 1)
    {u v c : ℝ} (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hA : u * a.re + v * a.im = c) (hB : u * b.re + v * b.im = c)
    (hY : u * y.re + v * y.im = c) :
    y ∈ openSegment ℝ a b := by
  apply mem_openSegment_of_collinear_unit_points ha hb hab hy
  let s := y - a
  let d := b - a
  have hs : u * s.re + v * s.im = 0 := by
    simp only [s, sub_re, sub_im]
    linear_combination hY - hA
  have hd : u * d.re + v * d.im = 0 := by
    simp only [d, sub_re, sub_im]
    linear_combination hB - hA
  have hdet : s.im * d.re - s.re * d.im = 0 := by
    rcases hnonzero with hu | hv
    · refine (mul_eq_zero.1 (show u * (s.im * d.re - s.re * d.im) = 0 by
        linear_combination s.im * hd - d.im * hs)).resolve_left hu
    · refine (mul_eq_zero.1 (show v * (s.im * d.re - s.re * d.im) = 0 by
        linear_combination d.re * hs - s.re * hd)).resolve_left hv
  change (s / d).im = 0
  rw [Complex.div_im, ← sub_div, hdet, zero_div]

/-- An open intersection between chords with a shared endpoint forces
their other endpoints to coincide. -/
theorem second_endpoint_eq_of_openSegment_intersection
    {a b c y : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b)
    (hy₁ : y ∈ openSegment ℝ a b) (hy₂ : y ∈ openSegment ℝ a c) : b = c := by
  rw [openSegment_eq_image_lineMap] at hy₁ hy₂
  obtain ⟨s, hs, hsy⟩ := hy₁
  obtain ⟨t, ht, hty⟩ := hy₂
  have he := hty.trans hsy.symm
  simp only [AffineMap.lineMap_apply_module', Complex.real_smul] at he
  have hmul := add_right_cancel he
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
  have hparam : c = a + ((s / t : ℝ) : ℂ) * (b - a) := by
    have h : c - a = ((s : ℂ) * (b - a)) / (t : ℂ) :=
      (eq_div_iff ht₀).2 (by simpa only [mul_comm] using hmul)
    rw [Complex.ofReal_div, div_mul_eq_mul_div₀, ← h]
    ring
  have hparam' := hparam.symm ▸ normSq_add_real_mul_sub_of_unit ha hb (s / t)
  rw [normSq_eq_one_of_norm hc] at hparam'
  have hprod : (s / t) * (s / t - 1) * Complex.normSq (b - a) = 0 := by linarith
  have hnorm : Complex.normSq (b - a) ≠ 0 := Complex.normSq_eq_zero.not.2 (sub_ne_zero.2 hab.symm)
  have hrat : s / t - 1 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hnorm)).resolve_left
    (div_pos hs.1 ht.1).ne'
  rw [sub_eq_zero.1 hrat, Complex.ofReal_one, one_mul] at hparam
  linear_combination -hparam

/-- Interior points of the Cayley axis go to the chord between its two
ideal endpoints in Klein coordinates. -/
theorem kleinDisc_mem_openSegment_of_cayleyAt_re {ζ z : ℂ}
    (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) {x : ℝ} (haxis : (cayleyAt ζ z).re = x) :
    kleinDisc z ∈ openSegment ℝ (cayleyLow ζ x) ζ := by
  let u := x * ζ.re + ζ.im
  let v := x * ζ.im - ζ.re
  have hnorm := normSq_eq_one_of_norm hζ
  have hnorm' : ζ.re * ζ.re + ζ.im * ζ.im = 1 := hnorm
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    have he : u ^ 2 + v ^ 2 = x ^ 2 + 1 := by
      simp only [u, v]
      linear_combination (x ^ 2 + 1) * hnorm'
    rw [h.1, h.2] at he
    nlinarith
  have hline {w : ℂ} (hw : -(w * conj ζ).im = x * (1 - (w * conj ζ).re)) :
      u * w.re + v * w.im = x := by
    simp only [mul_re, mul_im, conj_re, conj_im] at hw
    dsimp [u, v]
    linear_combination hw
  have hl := norm_cayleyLow hζ x
  refine mem_openSegment_of_real_line (c := x) hl hζ (cayleyLow_ne hζ x)
    (norm_kleinDisc_lt_one hz) hnonzero ?_ ?_ ?_
  · apply hline
    have he : (cayleyAt ζ (cayleyLow ζ x)).re - x = 0 := by
      simpa [sub_re] using congrArg Complex.re (cayleyAt_cayleyLow hζ x)
    have hp := (cayleyAt_re_eq_iff_kleinDisc hζ (cayleyLow_ne hζ x) x).1
      (sub_eq_zero.1 he)
    simpa only [kleinDisc_eq_self_of_norm_eq_one hl] using hp
  · dsimp [u, v]
    linear_combination x * hnorm'
  · have hne : z ≠ ζ := fun he => (sub_ne_zero_of_norm hζ hz) (sub_eq_zero.2 he.symm)
    exact hline ((cayleyAt_re_eq_iff_kleinDisc hζ hne x).1 haxis)

end Thurston

