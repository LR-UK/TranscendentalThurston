module

public import Thurston.Topology.DeckBoundary

@[expose] public section

/-! # Disc automorphisms permuting the axis endpoints

In Cayley coordinates `N = cayleyAt ζ - x`, the axis runs from `ζ₋ = cayleyLow ζ x` to `ζ`.

* `dilation_of_fixes_endpoints`: a disc automorphism fixing `ζ` and `ζ₋` is a dilation
  `N ∘ h = c N` with `c > 0`. Proof: `cayley_comp_eq` makes `N ∘ h` affine; fixing `ζ₋` (where
  `N = 0`) kills the constant; and `c w ∈ ℍ` for all `w ∈ ℍ` forces `c` to be a positive real.
* `false_of_swaps_endpoints`: a fixed-point-free disc automorphism cannot swap `ζ` and `ζ₋`.
  Proof: such an `h` fixes some `ζ'` on the circle (`exists_fixed_circle`). In the Cayley
  coordinate at `ζ'` it is affine, `w ↦ κ w + β`, and this holds also at boundary points other
  than `ζ'`. Swapping two points with distinct coordinates forces `κ = -1`, but `w ↦ -w + β`
  does not map `ℍ` into `ℍ`.

These are the case analysis of the injectivity step of band route A.
-/

open Set Metric Complex Topology

noncomputable section

namespace Thurston

/-- The Cayley map is injective off `ζ`. -/
theorem cayleyAt_injOn_compl {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z w : ℂ} (hz : ζ - z ≠ 0) (hw : ζ - w ≠ 0)
    (h : cayleyAt ζ z = cayleyAt ζ w) : z = w := by
  rw [← cayleyInv_cayleyAt' hζ hz 0, ← cayleyInv_cayleyAt' hζ hw 0, h]

/-- A positive-real test: `c w ∈ ℍ` for all `w ∈ ℍ` forces `c > 0` real. -/
theorem real_pos_of_mul_mem_upper {c : ℂ} (h : ∀ w : ℂ, 0 < w.im → 0 < (c * w).im) :
    c.im = 0 ∧ 0 < c.re := by
  have key : ∀ s : ℝ, 0 < c.re + c.im * s := fun s => by
    have := h (s + I) (by simp)
    simpa [mul_im, add_comm] using this
  have him : c.im = 0 := by
    by_contra hne
    have := key (-(c.re + 1) / c.im)
    field_simp at this
    linarith
  refine ⟨him, ?_⟩
  simpa [him] using key 0

/-- **A disc automorphism fixing both axis endpoints is a dilation.** -/
theorem dilation_of_fixes_endpoints {ζ : ℂ} {x : ℝ} (hζ : ‖ζ‖ = 1) {h : ℂ → ℂ}
    (hh : IsDiskAutPlus h) (h1 : h ζ = ζ) (h2 : h (cayleyLow ζ x) = cayleyLow ζ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (h z) - x = c * (cayleyAt ζ z - x) := by
  have hhD := isDiskAutPlus_mapsTo_disk h hh
  obtain ⟨h', hh', -, hh'r⟩ := isDiskAutPlus_inv h hh
  obtain ⟨lam, a, hlam, ha, hform⟩ := hh
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hden := diskAut_denom_ne_zero a ζ ha hζ.le
  have hP : star a * ζ ^ 2 + (lam - 1) * ζ - lam * a = 0 := by
    have := h1
    rw [hform, diskAut, mul_div_assoc', div_eq_iff hden] at this
    linear_combination this
  have hκ : lam + star a * ζ ≠ 0 := by
    intro h
    have h' : ‖star a * ζ‖ = ‖lam‖ := by
      rw [show star a * ζ = -lam by linear_combination h, norm_neg]
    rw [norm_mul, norm_star, hζ, mul_one, hlam] at h'
    linarith
  set κ := (1 - star a * ζ) / (lam + star a * ζ) with hκdef
  set β := κ * I - I + 2 * I * ζ * star a / (lam + star a * ζ) with hβdef
  have hconj : ∀ z : ℂ, ‖z‖ ≤ 1 → ζ - z ≠ 0 → cayleyAt ζ (h z) = κ * cayleyAt ζ z + β :=
    fun z hz hzζ => by
      rw [hform]; unfold diskAut
      exact cayley_comp_eq hP (diskAut_denom_ne_zero a z ha hz) hzζ hκ hζ0
  -- the constant term from the fixed point `ζ₋`
  have hlow := cayleyAt_cayleyLow hζ x
  have hlowne : ζ - cayleyLow ζ x ≠ 0 := sub_ne_zero.2 (cayleyLow_ne hζ x).symm
  have hβ : β = x - κ * x := by
    have := hconj _ (norm_cayleyLow hζ x).le hlowne
    rw [h2, sub_eq_zero.1 hlow] at this
    linear_combination -this
  have hlin : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (h z) - x = κ * (cayleyAt ζ z - x) := fun z hz => by
    rw [hconj z hz.le (sub_ne_zero_of_norm hζ hz), hβ]; ring
  -- `κ` is a positive real
  have hup : ∀ w : ℂ, 0 < w.im → 0 < (κ * w).im := fun w hw => by
    set z := cayleyInv ζ x w
    have hz : ‖z‖ < 1 := norm_cayleyInv_lt hζ hw
    have := hlin z hz
    rw [cayleyAt_cayleyInv hζ hw] at this
    rw [← this]
    exact cayleyAt_sub_im_pos hζ (hhD z hz) x
  obtain ⟨hκi, hκr⟩ := real_pos_of_mul_mem_upper hup
  refine ⟨κ.re, hκr, fun z hz => ?_⟩
  rw [hlin z hz]
  congr 1
  exact Complex.ext rfl (by simp [hκi])

/-- **A fixed-point-free disc automorphism cannot swap the axis endpoints.** -/
theorem false_of_swaps_endpoints {ζ : ℂ} {x : ℝ} (hζ : ‖ζ‖ = 1) {h : ℂ → ℂ}
    (hh : IsDiskAutPlus h) (hfree : ∀ z : ℂ, ‖z‖ < 1 → h z ≠ z)
    (h1 : h ζ = cayleyLow ζ x) (h2 : h (cayleyLow ζ x) = ζ) : False := by
  have hhD := isDiskAutPlus_mapsTo_disk h hh
  obtain ⟨lam, a, hlam, ha, hform⟩ := hh
  obtain ⟨ζ', hζ', hP⟩ := exists_fixed_circle hlam ha (fun z hz => by rw [← hform]; exact hfree z hz)
  have hζ'0 : ζ' ≠ 0 := by rintro rfl; simp at hζ'
  have hκ : lam + star a * ζ' ≠ 0 := by
    intro h
    have h' : ‖star a * ζ'‖ = ‖lam‖ := by
      rw [show star a * ζ' = -lam by linear_combination h, norm_neg]
    rw [norm_mul, norm_star, hζ', mul_one, hlam] at h'
    linarith
  set κ := (1 - star a * ζ') / (lam + star a * ζ') with hκdef
  set β := κ * I - I + 2 * I * ζ' * star a / (lam + star a * ζ') with hβdef
  have hconj : ∀ z : ℂ, ‖z‖ ≤ 1 → ζ' - z ≠ 0 → cayleyAt ζ' (h z) = κ * cayleyAt ζ' z + β :=
    fun z hz hzζ => by
      rw [hform]; unfold diskAut
      exact cayley_comp_eq hP (diskAut_denom_ne_zero a z ha hz) hzζ hκ hζ'0
  -- `h` fixes `ζ'`
  have hfix : h ζ' = ζ' := by
    rw [hform, diskAut, mul_div_assoc', div_eq_iff (diskAut_denom_ne_zero a ζ' ha hζ'.le)]
    linear_combination hP
  set ζl := cayleyLow ζ x
  have hlnorm := norm_cayleyLow hζ x
  have hne : ζl ≠ ζ := cayleyLow_ne hζ x
  -- neither endpoint is `ζ'`
  have hζζ' : ζ' - ζ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; subst h
    exact hne (h1.symm.trans hfix)
  have hlζ' : ζ' - ζl ≠ 0 := by
    intro h; rw [sub_eq_zero] at h
    apply hne; rw [← h2, ← h, hfix]
  have e1 := hconj ζ hζ.le hζζ'
  have e2 := hconj ζl hlnorm.le hlζ'
  rw [h1] at e1
  rw [h2] at e2
  set P := cayleyAt ζ' ζ
  set Q := cayleyAt ζ' ζl
  have hPQ : P ≠ Q := fun h => hne (cayleyAt_injOn_compl hζ' hlζ' hζζ' h.symm)
  have hκm : κ = -1 := by
    have : (Q - P) * (1 + κ) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hPQ
    · linear_combination h
  -- `w ↦ -w + β` does not preserve the upper half-plane
  set w : ℂ := I * (|β.im| + 1) with hw
  have hwim : 0 < w.im := by simp [hw]; positivity
  set z := cayleyInv ζ' 0 w
  have hz : ‖z‖ < 1 := norm_cayleyInv_lt hζ' hwim
  have hzw : cayleyAt ζ' z = w := by
    have := cayleyAt_cayleyInv (x := 0) hζ' hwim
    simpa using this
  have himg := cayleyAt_sub_im_pos hζ' (hhD z hz) 0
  rw [ofReal_zero, sub_zero, hconj z hz.le (sub_ne_zero_of_norm hζ' hz), hzw, hκm] at himg
  simp only [add_im, mul_im, neg_re, neg_im, one_re, one_im, neg_zero, zero_mul, sub_zero,
    hw, mul_re, I_re, I_im] at himg
  simp only [add_re, ofReal_re, one_re] at himg
  have : β.im ≤ |β.im| := le_abs_self _
  linarith

end Thurston
