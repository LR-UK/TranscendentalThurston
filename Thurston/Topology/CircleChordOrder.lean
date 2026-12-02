module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Topology.Circle.Arc

@[expose] public section

/-! # The cyclic order of intersecting chords of the unit circle -/

open Set Complex TauCeti

namespace Thurston

/-- The signed area determinant on one side of the directed chord
from `a` to `c`. -/
def chordSide (a c z : ℂ) : ℝ :=
  (c - a).re * (z - a).im - (c - a).im * (z - a).re

private theorem sin_two_sub_identity (u v : ℝ) :
    Real.sin (2 * v) + Real.sin (2 * u) - Real.sin (2 * (u + v)) =
      4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination
    (-2 * Real.sin v * Real.cos v) * Real.sin_sq_add_cos_sq u +
      (-2 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq v

theorem chordSide_unit_angles (a c b : ℝ) :
    chordSide (Complex.exp (a * I)) (Complex.exp (c * I)) (Complex.exp (b * I)) =
      4 * Real.sin ((c - a) / 2) * Real.sin ((b - c) / 2) * Real.sin ((b - a) / 2) := by
  have he : chordSide (Complex.exp (a * I)) (Complex.exp (c * I)) (Complex.exp (b * I)) =
      Real.sin (b - c) + Real.sin (c - a) - Real.sin (b - a) := by
    simp only [chordSide, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.sin_sub]
    ring
  rw [he]
  have h := sin_two_sub_identity ((c - a) / 2) ((b - c) / 2)
  rw [show 2 * ((b - c) / 2) = b - c by ring,
    show 2 * ((c - a) / 2) = c - a by ring,
    show (c - a) / 2 + (b - c) / 2 = (b - a) / 2 by ring,
    show 2 * ((b - a) / 2) = b - a by ring] at h
  exact h

private theorem chordSide_lineMap (a c b d : ℂ) (t : ℝ) :
    chordSide a c (AffineMap.lineMap b d t) =
      (1 - t) * chordSide a c b + t * chordSide a c d := by
  rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
  simp only [chordSide, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, zero_add, sub_zero]
  ring

private theorem chordSide_mid_zero {a c y : ℂ} (hy : y ∈ openSegment ℝ a c) :
    chordSide a c y = 0 := by
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, -, rfl⟩ := hy
  rw [chordSide_lineMap]
  simp [chordSide, mul_comm]

/-- Two chords with four distinct ideal ends can meet in the open disc
only when the two pairs of ends alternate. -/
theorem alternating_angles_of_openSegment_intersection
    {a b c d : ℝ} (hab : a < b) (hac : a < c) (had : a < d)
    (hba : b < a + 2 * Real.pi) (hca : c < a + 2 * Real.pi) (hda : d < a + 2 * Real.pi)
    (hbc : b ≠ c) (hdc : d ≠ c) {y : ℂ}
    (hy₁ : y ∈ openSegment ℝ (Complex.exp (a * I)) (Complex.exp (c * I)))
    (hy₂ : y ∈ openSegment ℝ (Complex.exp (b * I)) (Complex.exp (d * I))) :
    (b < c ∧ c < d) ∨ (d < c ∧ c < b) := by
  have hsin (t : ℝ) (ht : a < t) (hta : t < a + 2 * Real.pi) :
      0 < Real.sin ((t - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosign (t : ℝ) (ht : a < t) (hta : t < a + 2 * Real.pi) :
      (0 < Real.sin ((t - c) / 2) ↔ c < t) ∧
      (Real.sin ((t - c) / 2) < 0 ↔ t < c) := by
    have hlt : (t - c) / 2 < Real.pi := by linarith
    have hgt : -Real.pi < (t - c) / 2 := by linarith
    have hp (h : c < t) : 0 < Real.sin ((t - c) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
    have hn (h : t < c) : Real.sin ((t - c) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hgt
    constructor
    · refine ⟨fun h => ?_, hp⟩
      by_contra! ht
      rcases lt_or_eq_of_le ht with ht | rfl
      · exact (not_lt_of_gt (hn ht)) h
      · simpa using h
    · refine ⟨fun h => ?_, hn⟩
      by_contra! ht
      rcases lt_or_eq_of_le ht with ht | he
      · exact (not_lt_of_gt (hp ht)) h
      · simpa [he] using h
  let A := Complex.exp (a * I)
  let C := Complex.exp (c * I)
  let B := Complex.exp (b * I)
  let D := Complex.exp (d * I)
  have hS₁ (t : ℝ) (ht : a < t) (hta : t < a + 2 * Real.pi) (htc : t < c) :
      chordSide A C (Complex.exp (t * I)) < 0 := by
    dsimp [A, C]
    rw [chordSide_unit_angles]
    have hneg := (hcosign t ht hta).2.2 htc
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hsin c hac hca)) hneg)
      (hsin t ht hta)
  have hS₂ (t : ℝ) (ht : a < t) (hta : t < a + 2 * Real.pi) (hct : c < t) :
      0 < chordSide A C (Complex.exp (t * I)) := by
    dsimp [A, C]
    rw [chordSide_unit_angles]
    have hpos := (hcosign t ht hta).1.2 hct
    exact mul_pos (mul_pos (mul_pos (by norm_num) (hsin c hac hca)) hpos) (hsin t ht hta)
  have hzero : chordSide A C y = 0 := chordSide_mid_zero hy₁
  rw [openSegment_eq_image_lineMap] at hy₂
  obtain ⟨t, ht, rfl⟩ := hy₂
  change chordSide A C (AffineMap.lineMap B D t) = 0 at hzero
  rw [chordSide_lineMap] at hzero
  have ht₁ : 0 < 1 - t := sub_pos.2 ht.2
  rcases lt_or_gt_of_ne hbc with hbc | hcb <;> rcases lt_or_gt_of_ne hdc with hdc | hcd
  · exact False.elim ((add_neg (mul_neg_of_pos_of_neg ht₁ (hS₁ b hab hba hbc))
      (mul_neg_of_pos_of_neg ht.1 (hS₁ d had hda hdc))).ne hzero)
  · exact Or.inl ⟨hbc, hcd⟩
  · exact Or.inr ⟨hdc, hcb⟩
  · exact False.elim ((add_pos (mul_pos ht₁ (hS₂ b hab hba hcb))
      (mul_pos ht.1 (hS₂ d had hda hcd))).ne' hzero)

/-- An open intersection of two circle chords with distinct endpoints
gives a cyclic order after reversing the second chord if necessary. -/
theorem exists_alternating_angles_of_openSegment_intersection
    (a b c d : Circle) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hdc : d ≠ c) {y : ℂ}
    (hy₁ : y ∈ openSegment ℝ (a : ℂ) (c : ℂ))
    (hy₂ : y ∈ openSegment ℝ (b : ℂ) (d : ℂ)) :
    ∃ A B C D : ℝ, A < B ∧ B < C ∧ C < D ∧ D < A + 2 * Real.pi ∧
      Circle.exp A = a ∧ Circle.exp C = c ∧
      ((Circle.exp B = b ∧ Circle.exp D = d) ∨ (Circle.exp B = d ∧ Circle.exp D = b)) := by
  let A := Complex.arg (a : ℂ)
  have hA : Circle.exp A = a := Circle.exp_arg a
  have harg {z : Circle} (hz : z ≠ a) : ∃ t ∈ Ioo A (A + 2 * Real.pi), Circle.exp t = z := by
    have h : z ∈ (Circle.exp '' Icc A A)ᶜ := by simpa [Icc_self, hA] using hz
    rwa [compl_circleExp_image_Icc] at h
  obtain ⟨B, hB, heB⟩ := harg hab.symm
  obtain ⟨C, hC, heC⟩ := harg hac.symm
  obtain ⟨D, hD, heD⟩ := harg had.symm
  have hbcoe : Complex.exp (B * I) = (b : ℂ) := (Circle.coe_exp B).symm.trans (congrArg Subtype.val heB)
  have hccoe : Complex.exp (C * I) = (c : ℂ) := (Circle.coe_exp C).symm.trans (congrArg Subtype.val heC)
  have hdcoe : Complex.exp (D * I) = (d : ℂ) := (Circle.coe_exp D).symm.trans (congrArg Subtype.val heD)
  have hacoe : Complex.exp (A * I) = (a : ℂ) := (Circle.coe_exp A).symm.trans (congrArg Subtype.val hA)
  have hBC : B ≠ C := fun he => hbc (heB.symm.trans (he ▸ heC))
  have hDC : D ≠ C := fun he => hdc (heD.symm.trans (he ▸ heC))
  rcases alternating_angles_of_openSegment_intersection hB.1 hC.1 hD.1 hB.2 hC.2 hD.2
      hBC hDC (by simpa only [hacoe, hccoe] using hy₁)
      (by simpa only [hbcoe, hdcoe] using hy₂) with h | h
  · exact ⟨A, B, C, D, hB.1, h.1, h.2, hD.2, hA, heC, Or.inl ⟨heB, heD⟩⟩
  · exact ⟨A, D, C, B, hD.1, h.1, h.2, hB.2, hA, heC, Or.inr ⟨heD, heB⟩⟩

end Thurston

