module

public import Thurston.Levy.FlatCylinderScale

@[expose] public section

/-! # Normalizing the direction of the coefficient of a flat cylinder -/

open Complex
noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The same cylinder and modulus can be represented by a unit-norm
rotation of its underlying differential. -/
theorem FlatCylChart.exists_norm_one_rotation {q : X → ℂ → ℂ}
    {c : ℂ} (hc : c ≠ 0) (D : FlatCylChart (c • q)) :
    ∃ (v : ℂ), ‖v‖ = 1 ∧ ∃ E : FlatCylChart (v • q),
      E.annulus.image = D.annulus.image ∧ E.annulus.mod = D.annulus.mod := by
  let a : ℝ := (Real.sqrt ‖c‖)⁻¹
  let v : ℂ := c / (‖c‖ : ℂ)
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hn)
  have hv : ‖v‖ = 1 := by
    rw [show v = c / (‖c‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn.le, div_self hn.ne']
  have hs : (a : ℂ) ^ 2 * c = v := by
    change (↑((Real.sqrt ‖c‖)⁻¹) : ℂ) ^ 2 * c = c / (‖c‖ : ℂ)
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hn.le, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have h : ∃ E : FlatCylChart (((a : ℂ) ^ 2) • (c • q)),
      E.annulus.image = D.annulus.image ∧ E.annulus.mod = D.annulus.mod := by
    obtain ⟨E, -, -, hi, hm⟩ := D.exists_rescale ha
    exact ⟨E, hi, hm⟩
  rw [smul_smul, hs] at h
  exact ⟨v, hv, h⟩

end Thurston
