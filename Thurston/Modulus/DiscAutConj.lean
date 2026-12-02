module

public import DouadyEarle.Basic
public import Thurston.Modulus.HalfPlaneQuotient
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Fixed-point-free disc automorphisms are dilations or translations of `ℍ` (band plan)

**Theorem** (`exists_halfPlane_conj`). Let `g` be a conformal automorphism of the unit disc
(`IsDiskAutPlus`) without fixed points in the open disc. Then there is a conformal bijection
`M : 𝔻 → ℍ` with either
* `M ∘ g = k · M` for a real `k > 0`, `k ≠ 1` (hyperbolic case), or
* `M ∘ g = M + t` for a real `t ≠ 0` (parabolic case).

Combined with `exists_confAnnulus_of_dilation_quotient`, the quotient of the disc by a hyperbolic
deck element is a round annulus. This is the planar model of the annular cover.

**Proof.**
1. `g(z) = λ(z - a)/(1 - āz)` has its fixed points at the roots of
   `ā z² + (λ-1) z - λa = 0`. The product of the roots has modulus `1`, and no root lies in the
   open disc, so some root `ζ` lies on the circle.
2. The Cayley map `N(z) = i(ζ+z)/(ζ-z)` sends `𝔻` onto `ℍ` and `ζ` to `∞`. Since
   `g(z) - ζ = (λ + āζ)(z - ζ)/(1 - āz)`, `N ∘ g = κ N + β` is affine (`cayley_comp_eq`).
3. An affine map of `ℍ` onto itself has `κ > 0` and `β ∈ ℝ` (`affine_halfPlane`).
4. If `κ = 1` this is a translation. Otherwise subtract the real fixed point
   `β/(1-κ)` to obtain a dilation.
-/

open Set Complex Metric

noncomputable section

namespace Thurston

/-- The Cayley map sending `ζ` (on the unit circle) to `∞` and the disc onto `ℍ`. -/
def cayleyAt (ζ z : ℂ) : ℂ := I * (ζ + z) / (ζ - z)

theorem cayleyAt_im {ζ z : ℂ} (hζ : normSq ζ = 1) (hz : ζ - z ≠ 0) :
    (cayleyAt ζ z).im = (1 - normSq z) / normSq (ζ - z) := by
  have hn : normSq (ζ - z) ≠ 0 := normSq_eq_zero.not.2 hz
  rw [cayleyAt, div_im]
  simp only [mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, zero_mul, one_mul,
    zero_sub, zero_add]
  rw [normSq_apply] at hζ
  rw [normSq_apply z]
  field_simp
  linear_combination hζ

theorem sub_ne_zero_of_norm {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) : ζ - z ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [h] at hζ; linarith

theorem normSq_eq_one_of_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) : normSq ζ = 1 := by
  rw [← Complex.sq_norm, hζ, one_pow]

theorem cayleyAt_mem {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) : cayleyAt ζ z ∈ upperHalf' := by
  show 0 < (cayleyAt ζ z).im
  have hne := sub_ne_zero_of_norm hζ hz
  rw [cayleyAt_im (normSq_eq_one_of_norm hζ) hne]
  refine div_pos ?_ (normSq_pos.2 hne)
  rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]

theorem cayleyAt_injOn {ζ : ℂ} (hζ : ‖ζ‖ = 1) : InjOn (cayleyAt ζ) (ball 0 1) := by
  intro z₁ h₁ z₂ h₂ h
  have h₁' := sub_ne_zero_of_norm hζ (mem_ball_zero_iff.1 h₁)
  have h₂' := sub_ne_zero_of_norm hζ (mem_ball_zero_iff.1 h₂)
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  unfold cayleyAt at h
  rw [div_eq_div_iff h₁' h₂'] at h
  have : 2 * I * ζ * (z₁ - z₂) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · simp [I_ne_zero, hζ0] at h0
  · exact sub_eq_zero.1 h0

theorem cayleyAt_image {ζ : ℂ} (hζ : ‖ζ‖ = 1) : cayleyAt ζ '' ball 0 1 = upperHalf' := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact cayleyAt_mem hζ (mem_ball_zero_iff.1 hz)
  · intro hw
    have hw' : (0 : ℝ) < w.im := hw
    have hI : w + I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    refine ⟨ζ * (w - I) / (w + I), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, norm_mul, hζ, one_mul, div_lt_one (norm_pos_iff.2 hI)]
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
        normSq_apply]
      simp; nlinarith
    · unfold cayleyAt
      have h2 : ζ - ζ * (w - I) / (w + I) ≠ 0 := by
        rw [show ζ - ζ * (w - I) / (w + I) = ζ * (2 * I) / (w + I) by field_simp; ring]
        exact div_ne_zero (mul_ne_zero hζ0 (by simp [I_ne_zero])) hI
      rw [div_eq_iff h2]
      field_simp
      ring_nf

theorem cayleyAt_differentiableAt {ζ z : ℂ} (hz : ζ - z ≠ 0) :
    DifferentiableAt ℂ (cayleyAt ζ) z := by
  unfold cayleyAt
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
    ((differentiableAt_const _).sub differentiableAt_id) hz

/-- At a fixed point `ζ`: `g(z) - ζ = (λ + āζ)(z - ζ)/(1 - āz)`. -/
theorem moebius_sub_fixed {lam a ζ z : ℂ} (hP : star a * ζ ^ 2 + (lam - 1) * ζ - lam * a = 0)
    (hz : 1 - star a * z ≠ 0) :
    lam * ((z - a) / (1 - star a * z)) - ζ = (lam + star a * ζ) * (z - ζ) / (1 - star a * z) := by
  rw [eq_div_iff hz, sub_mul, mul_assoc, div_mul_cancel₀ _ hz]
  linear_combination hP

/-- **Affine conjugation** by the Cayley map at a fixed point. -/
theorem cayley_comp_eq {lam a ζ z : ℂ}
    (hP : star a * ζ ^ 2 + (lam - 1) * ζ - lam * a = 0) (hz : 1 - star a * z ≠ 0)
    (hζz : ζ - z ≠ 0) (hκ : lam + star a * ζ ≠ 0) (hζ0 : ζ ≠ 0) :
    cayleyAt ζ (lam * ((z - a) / (1 - star a * z))) =
      (1 - star a * ζ) / (lam + star a * ζ) * cayleyAt ζ z +
        ((1 - star a * ζ) / (lam + star a * ζ) * I - I + 2 * I * ζ * star a / (lam + star a * ζ)) := by
  have hg : lam * ((z - a) / (1 - star a * z)) =
      ζ + (lam + star a * ζ) * (z - ζ) / (1 - star a * z) := by
    linear_combination moebius_sub_fixed hP hz
  have hD : (lam + star a * ζ) * (z - ζ) / (1 - star a * z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hκ (by intro h; apply hζz; linear_combination -h)) hz
  rw [hg]
  unfold cayleyAt
  have hzζ : z - ζ ≠ 0 := fun h => hζz (by linear_combination -h)
  rw [show ζ - (ζ + (lam + star a * ζ) * (z - ζ) / (1 - star a * z)) =
      -((lam + star a * ζ) * (z - ζ) / (1 - star a * z)) by ring]
  have hκ' : ζ * star a + lam ≠ 0 := by rwa [mul_comm, add_comm]
  field_simp [hκ', hκ, hzζ, hz]
  linear_combination (z - ζ) ^ 2 * mul_inv_cancel₀ hκ'

/-- An affine map of `ℍ` onto `ℍ` has a positive real slope and a real offset. -/
theorem affine_halfPlane {κ β : ℂ} (hinto : ∀ w ∈ upperHalf', κ * w + β ∈ upperHalf')
    (hsurj : ∀ w ∈ upperHalf', ∃ u ∈ upperHalf', w = κ * u + β) :
    κ.im = 0 ∧ 0 < κ.re ∧ β.im = 0 := by
  have him : ∀ w : ℂ, 0 < w.im → 0 < κ.re * w.im + κ.im * w.re + β.im := fun w hw => by
    have := hinto w hw
    simp only [upperHalf', mem_setOf_eq, add_im, mul_im] at this
    linarith
  -- the slope is real
  have hκi : κ.im = 0 := by
    by_contra h
    have := him (((-(κ.re + β.im + 1) / κ.im : ℝ) : ℂ) + I) (by simp)
    simp only [add_im, ofReal_im, I_im, zero_add, add_re, ofReal_re, I_re, add_zero] at this
    field_simp at this
    linarith
  have hlin : ∀ t : ℝ, 0 < t → 0 < κ.re * t + β.im := fun t ht => by
    have := him (t * I) (by simpa using ht)
    simp [hκi] at this; linarith
  have hre : 0 ≤ κ.re := by
    by_contra h
    push_neg at h
    have := hlin ((|β.im| + 1) / (-κ.re)) (div_pos (by positivity) (by linarith))
    have e : κ.re * ((|β.im| + 1) / (-κ.re)) = -(|β.im| + 1) := by
      field_simp [h.ne]
    rw [e] at this
    linarith [le_abs_self β.im]
  have hβ : β.im = 0 := by
    rcases lt_trichotomy β.im 0 with h | h | h
    · have := hlin (-β.im / (2 * (κ.re + 1))) (div_pos (by linarith) (by linarith))
      have e : κ.re * (-β.im / (2 * (κ.re + 1))) ≤ -β.im / 2 := by
        rw [mul_div_assoc']
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    · exact h
    · obtain ⟨u, hu, hwu⟩ := hsurj ((β.im / 2 : ℝ) * I) (by
        show (0 : ℝ) < (((β.im / 2 : ℝ) : ℂ) * I).im
        simp; linarith)
      have := congrArg Complex.im hwu
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        add_im, hκi, zero_mul] at this
      have hu' : (0 : ℝ) < u.im := hu
      nlinarith [mul_nonneg hre hu'.le]
  refine ⟨hκi, ?_, hβ⟩
  have := hlin 1 one_pos
  rw [hβ, mul_one, add_zero] at this
  exact this

/-- A disc automorphism without fixed points in the open disc has a fixed point on the circle. -/
theorem exists_fixed_circle {lam a : ℂ} (hlam : ‖lam‖ = 1) (ha : ‖a‖ < 1)
    (hfree : ∀ z : ℂ, ‖z‖ < 1 → lam * diskAut a z ≠ z) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ star a * ζ ^ 2 + (lam - 1) * ζ - lam * a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hfree 0 (by simp) (by simp [diskAut])
  have hsa : star a ≠ 0 := star_ne_zero.2 ha0
  have hden : ∀ z : ℂ, ‖z‖ < 1 → 1 - star a * z ≠ 0 := fun z hz =>
    diskAut_denom_ne_zero a z ha hz.le
  have hin : ∀ ζ : ℂ, ‖ζ‖ < 1 → star a * ζ ^ 2 + (lam - 1) * ζ - lam * a ≠ 0 := by
    intro ζ hζ hP
    apply hfree ζ hζ
    have h := moebius_sub_fixed (z := ζ) hP (hden ζ hζ)
    rw [sub_self, mul_zero, zero_div, sub_eq_zero] at h
    simpa [diskAut] using h
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (star a) (lam - 1) (-(lam * a)))
    two_pos
  have hd : discrim (star a) (lam - 1) (-(lam * a)) = s * s := by rw [← hs]; ring
  have hq := quadratic_eq_zero_iff hsa hd
  set z₁ := (-(lam - 1) + s) / (2 * star a) with hz₁
  set z₂ := (-(lam - 1) - s) / (2 * star a) with hz₂
  have hP : ∀ x, x = z₁ ∨ x = z₂ → star a * x ^ 2 + (lam - 1) * x - lam * a = 0 := by
    intro x hx
    have := (hq x).2 hx
    linear_combination this
  have hprod : z₁ * z₂ * star a = -(lam * a) := by
    rw [hz₁, hz₂]
    unfold discrim at hd
    field_simp
    linear_combination hd
  have hn : ‖z₁‖ * ‖z₂‖ = 1 := by
    have h := congrArg norm hprod
    rw [norm_mul, norm_mul, norm_star, norm_neg, norm_mul, hlam, one_mul] at h
    have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    field_simp at h
    exact h
  refine ⟨z₁, ?_, hP z₁ (Or.inl rfl)⟩
  rcases lt_trichotomy ‖z₁‖ 1 with h | h | h
  · exact absurd (hP z₁ (Or.inl rfl)) (hin z₁ h)
  · exact h
  · have h2 : ‖z₂‖ < 1 := by
      by_contra h2; push_neg at h2; nlinarith [norm_nonneg z₁]
    exact absurd (hP z₂ (Or.inr rfl)) (hin z₂ h2)

/-- **Fixed-point-free disc automorphisms are dilations or translations of `ℍ`.** -/
theorem exists_halfPlane_conj {g : ℂ → ℂ} (hg : IsDiskAutPlus g)
    (hfree : ∀ z : ℂ, ‖z‖ < 1 → g z ≠ z) :
    ∃ M : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ M z) ∧ InjOn M (ball 0 1) ∧
      M '' ball 0 1 = upperHalf' ∧
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ x : ℝ, ∀ z, M z = cayleyAt ζ z - x) ∧
      ((∃ k : ℝ, 0 < k ∧ k ≠ 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → M (g z) = k * M z) ∨
        (∃ t : ℝ, t ≠ 0 ∧ ∀ z : ℂ, ‖z‖ < 1 → M (g z) = M z + t)) := by
  have hgD : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ < 1 := isDiskAutPlus_mapsTo_disk g hg
  obtain ⟨g', hg', -, hg'r⟩ := isDiskAutPlus_inv g hg
  obtain ⟨lam, a, hlam, ha, hform⟩ := hg
  obtain ⟨ζ, hζ, hP⟩ := exists_fixed_circle hlam ha (fun z hz => by rw [← hform]; exact hfree z hz)
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hκ : lam + star a * ζ ≠ 0 := by
    intro h
    have h' : ‖star a * ζ‖ = ‖lam‖ := by
      rw [show star a * ζ = -lam by linear_combination h, norm_neg]
    rw [norm_mul, norm_star, hζ, mul_one, hlam] at h'
    linarith
  set κ := (1 - star a * ζ) / (lam + star a * ζ) with hκdef
  set β := κ * I - I + 2 * I * ζ * star a / (lam + star a * ζ) with hβdef
  have hconj : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (g z) = κ * cayleyAt ζ z + β := fun z hz => by
    rw [hform]; unfold diskAut
    exact cayley_comp_eq hP (diskAut_denom_ne_zero a z ha hz.le) (sub_ne_zero_of_norm hζ hz)
      hκ hζ0
  have hinto : ∀ w ∈ upperHalf', κ * w + β ∈ upperHalf' := by
    intro w hw
    rw [← cayleyAt_image hζ] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [← hconj z (mem_ball_zero_iff.1 hz)]
    exact cayleyAt_mem hζ (hgD z (mem_ball_zero_iff.1 hz))
  have hsurj : ∀ w ∈ upperHalf', ∃ u ∈ upperHalf', w = κ * u + β := by
    intro w hw
    rw [← cayleyAt_image hζ] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz' := mem_ball_zero_iff.1 hz
    have hg'z : ‖g' z‖ < 1 := isDiskAutPlus_mapsTo_disk g' hg' z hz'
    refine ⟨cayleyAt ζ (g' z), cayleyAt_mem hζ hg'z, ?_⟩
    rw [← hconj _ hg'z, hg'r z hz'.le]
  obtain ⟨hκi, hκr, hβi⟩ := affine_halfPlane hinto hsurj
  have hκeq : κ = (κ.re : ℂ) := Complex.ext rfl (by simp [hκi])
  have hβeq : β = (β.re : ℂ) := Complex.ext rfl (by simp [hβi])
  have hNinj := cayleyAt_injOn hζ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases h1 : κ.re = 1
  · refine ⟨cayleyAt ζ, fun z hz => cayleyAt_differentiableAt (sub_ne_zero_of_norm hζ hz),
      hNinj, cayleyAt_image hζ, ⟨ζ, hζ, 0, fun z => by simp⟩, Or.inr ⟨β.re, ?_, fun z hz => ?_⟩⟩
    · intro hβ0
      apply hfree 0 (by simp)
      have h := hconj 0 (by simp)
      rw [hκeq, h1, hβeq, hβ0] at h
      simp only [ofReal_one, one_mul, ofReal_zero, add_zero] at h
      exact hNinj (mem_ball_zero_iff.2 (hgD 0 (by simp))) h0 h
    · rw [hconj z hz, hκeq, h1, ← hβeq, ofReal_one, one_mul]
  · have h1' : (1 - (κ.re : ℂ)) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast Ne.symm h1
    set x₁ : ℂ := (β.re : ℂ) / (1 - (κ.re : ℂ)) with hx₁
    have hx₁re : x₁ = ((β.re / (1 - κ.re) : ℝ) : ℂ) := by rw [hx₁]; push_cast; rfl
    refine ⟨fun z => cayleyAt ζ z - x₁,
      fun z hz => (cayleyAt_differentiableAt (sub_ne_zero_of_norm hζ hz)).sub_const _,
      ?_, ?_, ⟨ζ, hζ, β.re / (1 - κ.re), fun z => by rw [hx₁re]⟩,
      Or.inl ⟨κ.re, hκr, h1, fun z hz => ?_⟩⟩
    · intro z₁ h₁ z₂ h₂ h
      exact hNinj h₁ h₂ (sub_left_injective h)
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        show 0 < (cayleyAt ζ z - x₁).im
        rw [hx₁re, sub_im, ofReal_im, sub_zero]
        exact cayleyAt_mem hζ (mem_ball_zero_iff.1 hz)
      · intro hw
        have hw' : w + x₁ ∈ upperHalf' := by
          show 0 < (w + x₁).im
          rw [hx₁re, add_im, ofReal_im, add_zero]; exact hw
        rw [← cayleyAt_image hζ] at hw'
        obtain ⟨z, hz, hzw⟩ := hw'
        exact ⟨z, hz, by simp only [hzw, add_sub_cancel_right]⟩
    · show cayleyAt ζ (g z) - x₁ = κ.re * (cayleyAt ζ z - x₁)
      rw [hconj z hz, hκeq, hβeq, hx₁]
      simp only [ofReal_re]
      field_simp
      ring

end Thurston
