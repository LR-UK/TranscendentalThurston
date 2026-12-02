module

public import Thurston.Analysis.RoydenGeometric
public import LiZhongQC.Ch02.S13_Representation

@[expose] public section

/-! # Reflection of a quasiconformal self-map of the disc with identity boundary values

Let `F` be a `K`-quasiconformal map of the unit disc onto itself that extends continuously to the
closed disc by the identity on the unit circle. Its conjugate `Φ = C⁻¹ ∘ F ∘ C` by the Cayley
transform `C : ℍ → Δ` (Li–Zhong's `cayley`) extends continuously to the closed upper half-plane
by the identity on `ℝ`. Reflecting across `ℝ` gives a homeomorphism `g` of `ℂ` that is
`K`-quasiconformal on `ℂ ∖ ℝ` (`abR_x_isKQC_conj` for the lower half-plane) and the identity on
`ℝ`, hence `K`-quasiconformal on `ℂ` by Royden's glueing lemma
(`Thurston.isKQC_univ_of_glueing`). Main result: `exists_homeomorph_reflect_cayley`.
-/

open Complex Set Metric LiZhongQC
open scoped ComplexConjugate

noncomputable section

namespace Thurston.MS

/-! ### Quasiconformality on a disjoint union -/

/-- A homeomorphism of `ℂ` that is `K`-q.c. on two disjoint open sets is `K`-q.c. on their union:
the closure of a quadrilateral is connected. -/
theorem isKQC_union_of_homeomorph (g : ℂ ≃ₜ ℂ) {U V : Set ℂ} {K : ℝ}
    (hU : IsKQC g U K) (hV : IsKQC g V K) (hUV : Disjoint U V) : IsKQC g (U ∪ V) K := by
  refine ⟨hU.1.union hV.1, hU.2.1, Thurston.isHomeomorphOnto_homeomorph g _, fun Q hQ => ?_⟩
  have hsub : Q.dom ⊆ U ∪ V := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hQ (subset_closure (mem_image_of_mem _ hz))
    rwa [OnePoint.coe_injective hyz] at hy
  have hconn : IsPreconnected Q.dom := Q.isTopQuad.1.2.1.isPreconnected
  have key : ∀ {A B : Set ℂ}, IsOpen B → Disjoint A B → Q.dom ⊆ A →
      closure (toExt Q.dom) ⊆ toExt (A ∪ B) → closure (toExt Q.dom) ⊆ toExt A := by
    intro A B hB hAB hdA hcl p hp
    have hp' := hcl hp
    rw [toExt, image_union] at hp'
    rcases hp' with h | h
    · exact h
    · exfalso
      have hBo : IsOpen (toExt B) := OnePoint.isOpen_image_coe.2 hB
      have hdisj : Disjoint (toExt A) (toExt B) :=
        (disjoint_image_iff OnePoint.coe_injective).2 hAB
      exact (hdisj.closure_left hBo).ne_of_mem (closure_mono (image_mono hdA) hp) h rfl
  rcases hconn.subset_or_subset hU.1 hV.1 hUV hsub with h | h
  · exact hU.2.2.2 Q (key hV.1 hUV h hQ)
  · rw [union_comm] at hQ
    exact hV.2.2.2 Q (key hU.1 hUV.symm h hQ)

/-! ### Reflection across the real axis -/

/-- The reflection across `ℝ` of a map of the closed upper half-plane. -/
def reflectUpper (Φ : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then Φ z else conj (Φ (conj z))

theorem continuous_reflectUpper {Φ : ℂ → ℂ} (hc : ContinuousOn Φ {z | 0 ≤ z.im})
    (hfix : ∀ z : ℂ, z.im = 0 → Φ z = z) : Continuous (reflectUpper Φ) := by
  refine continuous_if_le (f := fun _ => (0 : ℝ)) continuous_const continuous_im hc ?_ ?_
  · refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
    intro z hz
    simp only [mem_setOf_eq, conj_im] at hz ⊢
    linarith
  · intro z hz
    have hz' : z.im = 0 := hz.symm
    have hcz : conj z = z := Complex.conj_eq_iff_im.2 hz'
    rw [hcz, hfix z hz', hcz]

theorem reflectUpper_leftInverse {Φ Ψ : ℂ → ℂ} (hm : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (Φ z).im)
    (hm' : ∀ z : ℂ, 0 < z.im → 0 < (Φ z).im) (hΨΦ : ∀ z : ℂ, 0 ≤ z.im → Ψ (Φ z) = z) (z : ℂ) :
    reflectUpper Ψ (reflectUpper Φ z) = z := by
  unfold reflectUpper
  by_cases hz : 0 ≤ z.im
  · rw [if_pos hz, if_pos (hm z hz), hΨΦ z hz]
  · have hz' : 0 < (conj z).im := by simp only [conj_im]; linarith
    have h1 : ¬ 0 ≤ (conj (Φ (conj z))).im := by
      simp only [conj_im, not_le]; linarith [hm' _ hz']
    rw [if_neg hz, if_neg h1, conj_conj, hΨΦ _ hz'.le, conj_conj]

/-- The reflection of a homeomorphism of the closed upper half-plane fixing `ℝ` pointwise. -/
def reflectHomeomorph (Φ Ψ : ℂ → ℂ) (hΦc : ContinuousOn Φ {z | 0 ≤ z.im})
    (hΨc : ContinuousOn Ψ {z | 0 ≤ z.im}) (hΦfix : ∀ z : ℂ, z.im = 0 → Φ z = z)
    (hΨfix : ∀ z : ℂ, z.im = 0 → Ψ z = z) (hΦm : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (Φ z).im)
    (hΨm : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (Ψ z).im) (hΦm' : ∀ z : ℂ, 0 < z.im → 0 < (Φ z).im)
    (hΨm' : ∀ z : ℂ, 0 < z.im → 0 < (Ψ z).im) (hΨΦ : ∀ z : ℂ, 0 ≤ z.im → Ψ (Φ z) = z)
    (hΦΨ : ∀ z : ℂ, 0 ≤ z.im → Φ (Ψ z) = z) : ℂ ≃ₜ ℂ where
  toFun := reflectUpper Φ
  invFun := reflectUpper Ψ
  left_inv := reflectUpper_leftInverse hΦm hΦm' hΨΦ
  right_inv := reflectUpper_leftInverse hΨm hΨm' hΦΨ
  continuous_toFun := continuous_reflectUpper hΦc hΦfix
  continuous_invFun := continuous_reflectUpper hΨc hΨfix

/-- A homeomorphism of `ℂ` that is the reflection of a `K`-q.c. map of `ℍ` and fixes `ℝ`
pointwise is `K`-q.c. on `ℂ`. -/
theorem isKQC_univ_of_reflectUpper (g : ℂ ≃ₜ ℂ) {Φ : ℂ → ℂ} {K : ℝ}
    (hg : ∀ z, g z = reflectUpper Φ z) (hΦ : IsKQC Φ upperHalf K)
    (hfix : ∀ x : ℂ, x.im = 0 → g x = x) : IsKQC g univ K := by
  have hup : IsKQC g upperHalf K :=
    ad_isKQC_congr hΦ fun z hz => by rw [hg, reflectUpper, if_pos (le_of_lt hz)]
  have hlow : IsKQC g lowerHalf K := by
    have h := abR_x_isKQC_conj hΦ
    have he : conj ⁻¹' upperHalf = lowerHalf := by ext z; simp [upperHalf, lowerHalf]
    rw [he] at h
    exact ad_isKQC_congr h fun z hz => by
      rw [hg, reflectUpper, if_neg (not_le.2 hz)]
  have hdisj : Disjoint upperHalf lowerHalf := by
    refine disjoint_left.2 fun z h1 h2 => ?_
    simp only [upperHalf, lowerHalf, mem_setOf_eq] at h1 h2
    linarith
  refine Thurston.isKQC_univ_of_glueing g (U := upperHalf ∪ lowerHalf) (fun x hx => hfix x ?_)
    (isKQC_union_of_homeomorph g hup hlow hdisj)
  simp only [upperHalf, lowerHalf, mem_union, mem_setOf_eq, not_or, not_lt] at hx
  linarith [hx.1, hx.2]

/-! ### Inverse of a homeomorphism of a compact set -/

theorem continuousOn_invFunOn_of_isCompact {F : ℂ → ℂ} {s : Set ℂ} (hs : IsCompact s)
    (hc : ContinuousOn F s) (hi : InjOn F s) (himg : F '' s = s) :
    ContinuousOn (Function.invFunOn F s) s := by
  have hsurj : SurjOn F s s := by intro w hw; rw [himg]; exact hw
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ s), ((hs.inter_left ht).image_of_continuousOn
    (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hwt, hws⟩
    exact ⟨⟨_, ⟨hwt, hsurj.mapsTo_invFunOn hws⟩, hsurj.rightInvOn_invFunOn hws⟩, hws⟩
  · rintro ⟨⟨z, ⟨hzt, hzs⟩, rfl⟩, hws⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hzs]; exact hzt, hws⟩

/-! ### The Cayley transform on the closed half-plane -/

theorem add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `4 Im z = |z + i|² (1 - |C z|²)`. -/
theorem four_mul_im_eq_cayley {z : ℂ} (hz : z + I ≠ 0) :
    4 * z.im = ‖z + I‖ ^ 2 * (1 - ‖cayley z‖ ^ 2) := by
  have hk := normSq_cayley_key z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hk
  have hn : ‖z + I‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [cayley, norm_div, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
  linarith

theorem cayley_ne_one {z : ℂ} (hz : z + I ≠ 0) : cayley z ≠ 1 := by
  rw [cayley, Ne, div_eq_one_iff_eq hz]
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem cayleyInv_add_I_ne_zero {w : ℂ} (hw : w ≠ 1) : cayleyInv w + I ≠ 0 := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have : cayleyInv w + I = 2 * I / (1 - w) := by
    rw [cayleyInv]; field_simp; ring
  rw [this]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1

theorem cayley_cayleyInv' {w : ℂ} (hw : w ≠ 1) : cayley (cayleyInv w) = w := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have h2 : cayleyInv w + I = 2 * I / (1 - w) := by
    rw [cayleyInv]; field_simp; ring
  have h3 : cayleyInv w - I = 2 * I * w / (1 - w) := by
    rw [cayleyInv]; field_simp; ring
  rw [cayley, h2, h3]
  field_simp

theorem cayleyInv_cayley' {z : ℂ} (hz : z + I ≠ 0) : cayleyInv (cayley z) = z := by
  have h1 : 1 - cayley z = 2 * I / (z + I) := by
    rw [cayley]; field_simp; ring
  have h2 : 1 + cayley z = 2 * z / (z + I) := by
    rw [cayley]; field_simp; ring
  rw [cayleyInv, h1, h2]
  field_simp

theorem isConformalOnto_cayleyInv : IsConformalOnto cayleyInv unitDisc upperHalf := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    unfold cayleyInv
    exact (((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) (cayleyInv_den_ne_zero hw')).differentiableWithinAt
  · intro z hz w hw hzw
    rw [← cayley_cayleyInv (mem_ball_zero_iff.1 hz), hzw, cayley_cayleyInv (mem_ball_zero_iff.1 hw)]
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact cayleyInv_mem_upperHalf (mem_ball_zero_iff.1 hw)
    · exact ⟨cayley z, cayley_mem_unitDisc hz, cayleyInv_cayley hz⟩

/-! ### The Cayley conjugate of a self-map of the closed disc -/

/-- The Cayley conjugate `C⁻¹ ∘ F ∘ C`, a self-map of the closed upper half-plane. -/
def cayleyConj (F : ℂ → ℂ) (z : ℂ) : ℂ := cayleyInv (F (cayley z))

section CayleyConj

variable {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1)) (hball : MapsTo F (ball 0 1) (ball 0 1))
  (hid : ∀ z : ℂ, ‖z‖ = 1 → F z = z)
include hball hid

theorem norm_le_one_and_ne_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : ‖F z‖ ≤ 1 ∧ F z ≠ 1 := by
  rcases hz.lt_or_eq with h | h
  · have := mem_ball_zero_iff.1 (hball (mem_ball_zero_iff.2 h))
    refine ⟨this.le, fun h1 => ?_⟩
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  · rw [hid z h]; exact ⟨h.le, hz1⟩

theorem cayleyConj_props {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (cayleyConj F z).im ∧ (0 < z.im → 0 < (cayleyConj F z).im) ∧
      (z.im = 0 → cayleyConj F z = z) := by
  have hzI := add_I_ne_zero_of_im_nonneg hz
  have hk := four_mul_im_eq_cayley hzI
  have hzn : ‖cayley z‖ ≤ 1 := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg ‖z + I‖, norm_pos_iff.2 hzI, mul_pos (pow_pos (norm_pos_iff.2 hzI) 2)
      (by nlinarith : 0 < ‖cayley z‖ ^ 2 - 1)]
  obtain ⟨hwn, hw1⟩ := norm_le_one_and_ne_one hball hid hzn (cayley_ne_one hzI)
  set w := F (cayley z) with hw
  have hξI := cayleyInv_add_I_ne_zero hw1
  have hk' := four_mul_im_eq_cayley hξI
  rw [cayley_cayleyInv' hw1] at hk'
  have hpos : 0 < ‖cayleyInv w + I‖ ^ 2 := pow_pos (norm_pos_iff.2 hξI) 2
  refine ⟨?_, fun him => ?_, fun him => ?_⟩
  · have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    show 0 ≤ (cayleyInv w).im
    nlinarith
  · have hlt : ‖cayley z‖ < 1 := by
      by_contra h
      push_neg at h
      have hzz : 0 < ‖z + I‖ ^ 2 := pow_pos (norm_pos_iff.2 hzI) 2
      have h2 : 0 ≤ ‖cayley z‖ ^ 2 - 1 := by nlinarith
      nlinarith [mul_nonneg hzz.le h2]
    have hwl : ‖w‖ < 1 := mem_ball_zero_iff.1 (hball (mem_ball_zero_iff.2 hlt))
    have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    show 0 < (cayleyInv w).im
    nlinarith
  · have hzz : 0 < ‖z + I‖ ^ 2 := pow_pos (norm_pos_iff.2 hzI) 2
    have h1 : ‖cayley z‖ = 1 := by
      have : ‖cayley z‖ ^ 2 = 1 := by
        rw [him, mul_zero] at hk
        have := (mul_eq_zero.1 hk.symm).resolve_left hzz.ne'
        linarith
      nlinarith [norm_nonneg (cayley z)]
    show cayleyInv w = z
    rw [hw, hid _ h1, cayleyInv_cayley' hzI]

include hc in
theorem continuousOn_cayleyConj : ContinuousOn (cayleyConj F) {z | 0 ≤ z.im} := by
  have hC : ContinuousOn cayley {z : ℂ | 0 ≤ z.im} := by
    unfold cayley
    exact (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn fun z hz => add_I_ne_zero_of_im_nonneg hz
  have hCi : ContinuousOn cayleyInv {w : ℂ | w ≠ 1} := by
    unfold cayleyInv
    exact (continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun w hw => sub_ne_zero.2 (Ne.symm hw)
  have hmaps : MapsTo cayley {z : ℂ | 0 ≤ z.im} (closedBall 0 1 ∩ {w | w ≠ 1}) := by
    intro z hz
    have hzI := add_I_ne_zero_of_im_nonneg hz
    have hk := four_mul_im_eq_cayley hzI
    refine ⟨mem_closedBall_zero_iff.2 ?_, cayley_ne_one hzI⟩
    by_contra h
    push_neg at h
    have hzz : 0 < ‖z + I‖ ^ 2 := pow_pos (norm_pos_iff.2 hzI) 2
    have : 0 < ‖cayley z‖ ^ 2 - 1 := by nlinarith
    have hz' : 0 ≤ z.im := hz
    nlinarith
  have hFm : MapsTo F (closedBall 0 1 ∩ {w | w ≠ 1}) {w | w ≠ 1} := fun w hw =>
    (norm_le_one_and_ne_one hball hid (mem_closedBall_zero_iff.1 hw.1) hw.2).2
  exact hCi.comp ((hc.mono inter_subset_left).comp hC hmaps) (hFm.comp hmaps)

end CayleyConj

theorem cayleyConj_comp {F G : ℂ → ℂ} (hball : MapsTo F (ball 0 1) (ball 0 1))
    (hid : ∀ z : ℂ, ‖z‖ = 1 → F z = z) (hGF : ∀ z ∈ closedBall (0 : ℂ) 1, G (F z) = z) {z : ℂ}
    (hz : 0 ≤ z.im) : cayleyConj G (cayleyConj F z) = z := by
  have hzI := add_I_ne_zero_of_im_nonneg hz
  have hk := four_mul_im_eq_cayley hzI
  have hzn : ‖cayley z‖ ≤ 1 := by
    by_contra h
    push_neg at h
    have hzz : 0 < ‖z + I‖ ^ 2 := pow_pos (norm_pos_iff.2 hzI) 2
    have : 0 < ‖cayley z‖ ^ 2 - 1 := by nlinarith
    nlinarith
  have hw1 := (norm_le_one_and_ne_one hball hid hzn (cayley_ne_one hzI)).2
  rw [cayleyConj, cayleyConj, cayley_cayleyInv' hw1, hGF _ (mem_closedBall_zero_iff.2 hzn),
    cayleyInv_cayley' hzI]

/-- **Reflection.** A `K`-q.c. map `F` of the unit disc onto itself which is continuous on the
closed disc and the identity on the unit circle gives a `K`-q.c. homeomorphism `g` of `ℂ` that
fixes `ℝ` pointwise and agrees with the Cayley conjugate `C⁻¹ ∘ F ∘ C` on `ℍ`. -/
theorem exists_homeomorph_reflect_cayley {F : ℂ → ℂ} {K : ℝ} (hF : IsKQC F (ball 0 1) K)
    (hc : ContinuousOn F (closedBall 0 1)) (himg : F '' ball 0 1 = ball 0 1)
    (hid : ∀ z : ℂ, ‖z‖ = 1 → F z = z) :
    ∃ g : ℂ ≃ₜ ℂ, IsKQC g univ K ∧ (∀ x : ℝ, g x = x) ∧
      ∀ z : ℂ, 0 < z.im → g z = cayleyInv (F (cayley z)) := by
  set B : Set ℂ := closedBall 0 1 with hB
  have hball : MapsTo F (ball 0 1) (ball 0 1) := fun z hz => himg ▸ mem_image_of_mem F hz
  have hinjb : InjOn F (ball 0 1) := hF.2.2.1.2.1
  have hinj : InjOn F B := by
    intro z hz w hw hzw
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz' | hz' <;>
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw' | hw'
    · exact hinjb (mem_ball_zero_iff.2 hz') (mem_ball_zero_iff.2 hw') hzw
    · have := mem_ball_zero_iff.1 (hball (mem_ball_zero_iff.2 hz'))
      rw [hzw, hid w hw', hw'] at this; exact absurd this (lt_irrefl 1)
    · have := mem_ball_zero_iff.1 (hball (mem_ball_zero_iff.2 hw'))
      rw [← hzw, hid z hz', hz'] at this; exact absurd this (lt_irrefl 1)
    · rwa [hid z hz', hid w hw'] at hzw
  have himgB : F '' B = B := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz' | hz'
      · exact ball_subset_closedBall (hball (mem_ball_zero_iff.2 hz'))
      · rw [hid z hz']; exact hz
    · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw' | hw'
      · obtain ⟨z, hz, rfl⟩ := himg.symm ▸ mem_ball_zero_iff.2 hw'
        exact ⟨z, ball_subset_closedBall hz, rfl⟩
      · exact ⟨w, hw, hid w hw'⟩
  have hsurj : SurjOn F B B := by intro w hw; rw [himgB]; exact hw
  set G := Function.invFunOn F B with hGdef
  have hGc : ContinuousOn G B :=
    continuousOn_invFunOn_of_isCompact (isCompact_closedBall 0 1) hc hinj himgB
  have hGF : ∀ z ∈ B, G (F z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hFG : ∀ w ∈ B, F (G w) = w := fun w hw => hsurj.rightInvOn_invFunOn hw
  have hGB : ∀ w ∈ B, G w ∈ B := fun w hw => hsurj.mapsTo_invFunOn hw
  have hGid : ∀ w : ℂ, ‖w‖ = 1 → G w = w := by
    intro w hw
    have hwB : w ∈ B := mem_closedBall_zero_iff.2 hw.le
    rcases (mem_closedBall_zero_iff.1 (hGB w hwB)).lt_or_eq with h | h
    · have := mem_ball_zero_iff.1 (hball (mem_ball_zero_iff.2 h))
      rw [hFG w hwB, hw] at this; exact absurd this (lt_irrefl 1)
    · have := hFG w hwB
      rwa [hid _ h] at this
  have hGball : MapsTo G (ball 0 1) (ball 0 1) := by
    intro w hw
    have hwB : w ∈ B := ball_subset_closedBall hw
    rcases (mem_closedBall_zero_iff.1 (hGB w hwB)).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · have := hFG w hwB
      rw [hid _ h] at this
      rw [this]; exact hw
  have hFGc : ∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w := hFG
  have hGFc : ∀ z ∈ closedBall (0 : ℂ) 1, G (F z) = z := hGF
  let g : ℂ ≃ₜ ℂ := reflectHomeomorph (cayleyConj F) (cayleyConj G)
    (continuousOn_cayleyConj hc hball hid) (continuousOn_cayleyConj hGc hGball hGid)
    (fun z hz => (cayleyConj_props hball hid hz.ge).2.2 hz)
    (fun z hz => (cayleyConj_props hGball hGid hz.ge).2.2 hz)
    (fun z hz => (cayleyConj_props hball hid hz).1)
    (fun z hz => (cayleyConj_props hGball hGid hz).1)
    (fun z hz => (cayleyConj_props hball hid hz.le).2.1 hz)
    (fun z hz => (cayleyConj_props hGball hGid hz.le).2.1 hz)
    (fun z hz => cayleyConj_comp hball hid hGFc hz)
    (fun z hz => cayleyConj_comp hGball hGid hFGc hz)
  have hgfix : ∀ x : ℂ, x.im = 0 → g x = x := by
    intro x hx
    show reflectUpper (cayleyConj F) x = x
    rw [reflectUpper, if_pos hx.ge]
    exact (cayleyConj_props hball hid hx.ge).2.2 hx
  have hΦ : IsKQC (cayleyConj F) upperHalf K := by
    have hCimg : cayley '' upperHalf = ball 0 1 := isConformalOnto_cayley.2.2
    have h1 := isKQC_one_of_conformal (D := upperHalf) (isOpen_lt continuous_const continuous_im)
      isConformalOnto_cayley
    have h2 := thm7_1_comp h1 hF hCimg.le
    have h3 := isKQC_one_of_conformal Metric.isOpen_ball isConformalOnto_cayleyInv
    have h4 := thm7_1_comp h2 h3 (by
      rw [Function.comp_def]
      rintro _ ⟨z, hz, rfl⟩
      exact hball (hCimg ▸ mem_image_of_mem cayley hz))
    rw [one_mul, mul_one] at h4
    exact h4
  refine ⟨g, isKQC_univ_of_reflectUpper g (fun z => rfl) hΦ hgfix,
    fun x => hgfix x (ofReal_im x), fun z hz => ?_⟩
  show reflectUpper (cayleyConj F) z = _
  rw [reflectUpper, if_pos hz.le, cayleyConj]

end Thurston.MS
