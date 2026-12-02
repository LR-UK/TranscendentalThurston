module

public import Thurston.Cylinder.CylinderData
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! # The natural periodic parameter of a round collar annulus -/

open Set Complex
open scoped Real

noncomputable section

namespace Thurston

/-- The exponential map of a horizontal strip onto a round annulus, with
arbitrary positive scaling of its real period and imaginary width. -/
theorem exists_roundAnnulus_flatStrip_parameter
    {r₁ r₂ scale : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hscale : 0 < scale) :
    let w := scale * Real.log (r₂ / r₁)
    let ℓ := 2 * π * scale
    ∃ g : ℂ → ℂ, g '' flatStrip w = LiZhongQC.annulus r₁ r₂ ∧
      (∀ z, HasDerivAt g ((-Complex.I / scale) * g z) z) ∧
      (∀ z, g (z + ℓ) = g z) ∧
      ∀ z z', g z = g z' → ∃ n : ℤ, z' = z + n * ℓ := by
  intro w ℓ
  let k : ℂ := -Complex.I / scale
  let g (z : ℂ) := r₁ * exp (k * z)
  have hscalec : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hr₁c : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.2 I_ne_zero) hscalec
  have hkre (z : ℂ) : (k * z).re = z.im / scale := by
    dsimp [k]
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have hnorm (z : ℂ) : ‖g z‖ = r₁ * Real.exp (z.im / scale) := by
    change ‖(r₁ : ℂ) * exp (k * z)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le, norm_exp, hkre]
  have hmem (z : ℂ) : g z ∈ LiZhongQC.annulus r₁ r₂ ↔ z ∈ flatStrip w := by
    change r₁ < ‖g z‖ ∧ ‖g z‖ < r₂ ↔ 0 < z.im ∧ z.im < w
    rw [hnorm]
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : 1 < Real.exp (z.im / scale) :=
        (lt_mul_iff_one_lt_right hr₁).1 hl
      have hu' : Real.exp (z.im / scale) < r₂ / r₁ :=
        (lt_div_iff₀ hr₁).2 (by rwa [mul_comm])
      refine ⟨(div_pos_iff_of_pos_right hscale).1 (Real.one_lt_exp_iff.1 hl'), ?_⟩
      have := (Real.lt_log_iff_exp_lt (div_pos (hr₁.trans hr) hr₁)).2 hu'
      exact (div_lt_iff₀ hscale).1 this |>.trans_eq (mul_comm _ _)
    · rintro ⟨hl, hu⟩
      have hl' := Real.one_lt_exp_iff.2 (div_pos hl hscale)
      have hu' : z.im / scale < Real.log (r₂ / r₁) := (div_lt_iff₀ hscale).2
        (hu.trans_eq (mul_comm _ _))
      have hu'' := (Real.lt_log_iff_exp_lt (div_pos (hr₁.trans hr) hr₁)).1 hu'
      exact ⟨(lt_mul_iff_one_lt_right hr₁).2 hl',
        by simpa only [mul_comm] using (lt_div_iff₀ hr₁).1 hu''⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (hmem z).2 hz
    intro ξ hξ
    have hξ₀ : ξ ≠ 0 := norm_pos_iff.1 (hr₁.trans hξ.1)
    let z := log (ξ / r₁) / k
    have he : g z = ξ := by
      change (r₁ : ℂ) * exp (k * (log (ξ / r₁) / k)) = ξ
      rw [show k * (log (ξ / r₁) / k) = log (ξ / r₁) by field_simp, exp_log (div_ne_zero hξ₀ hr₁c)]
      field_simp
    exact ⟨z, (hmem z).1 (he.symm ▸ hξ), he⟩
  · intro z
    have hlin : HasDerivAt (fun v : ℂ => k * v) k z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul k
    have hexp := ((hasDerivAt_exp (k * z)).comp z hlin).const_mul (r₁ : ℂ)
    change HasDerivAt g (k * g z) z
    have hmul : k * g z = (r₁ : ℂ) * (exp (k * z) * k) := by
      dsimp [g]
      ring
    rw [hmul]
    exact hexp
  · intro z
    have he : k * (ℓ : ℂ) = -(2 * π * I) := by
      dsimp [k, ℓ]
      push_cast
      field_simp
    change (r₁ : ℂ) * exp (k * (z + (ℓ : ℂ))) = (r₁ : ℂ) * exp (k * z)
    rw [mul_add, he, exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
  · intro z z' he
    have hx := mul_left_cancel₀ hr₁c he.symm
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hx
    refine ⟨-n, ?_⟩
    apply mul_left_cancel₀ hk
    rw [hn, mul_add]
    dsimp [k, ℓ]
    push_cast
    field_simp

end Thurston
