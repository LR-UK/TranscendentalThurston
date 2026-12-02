module

public import Thurston.Levy.NormalizeFlatCylinder
public import Thurston.Cylinder.ChooseOriginalCylinders

@[expose] public section

/-! # Changing the flat scale preserves maximality -/

open Set Complex LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- If a change of scale enlarged the annulus, rescaling back would
also enlarge the original annulus. -/
theorem FlatCylChart.isMaximal_of_same_image_of_rescale
    {q : X → ℂ → ℂ} (D : FlatCylChart q) (hD : D.IsMaximal)
    {a : ℝ} (ha : 0 < a) (E : FlatCylChart (((a : ℂ) ^ 2) • q))
    (hE : E.annulus.image = D.annulus.image) :
    E.IsMaximal := by
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  have heq : (((a⁻¹ : ℝ) : ℂ) ^ 2) • (((a : ℂ) ^ 2) • q) = q := by
    rw [smul_smul, Complex.ofReal_inv, ← mul_pow,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_pow, one_smul]
  intro F hEF
  have hInv : ∃ F' : FlatCylChart ((((a⁻¹ : ℝ) : ℂ) ^ 2) • (((a : ℂ) ^ 2) • q)),
      F'.annulus.image = F.annulus.image := by
    obtain ⟨F', -, -, hF', -⟩ := F.exists_rescale ha'
    exact ⟨F', hF'⟩
  rw [heq] at hInv
  obtain ⟨F', hF'⟩ := hInv
  rw [← E.image_annulus, ← F.image_annulus, hE, ← hF'] at hEF ⊢
  have hinc : D.F '' flatStrip D.w ⊆ F'.F '' flatStrip F'.w := by
    simpa only [D.image_annulus, F'.image_annulus] using hEF
  simpa only [D.image_annulus, F'.image_annulus] using hD F' hinc

/-- A maximal cylinder for any nonzero complex multiple admits a
unit-norm representative with the same image and modulus. -/
theorem FlatCylChart.exists_maximal_norm_one_rotation
    {q : X → ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (D : FlatCylChart (c • q)) (hD : D.IsMaximal) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ E : FlatCylChart (v • q), E.IsMaximal ∧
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
  have h : ∃ E : FlatCylChart (((a : ℂ) ^ 2) • (c • q)), E.IsMaximal ∧
      E.annulus.image = D.annulus.image ∧ E.annulus.mod = D.annulus.mod := by
    obtain ⟨E, -, -, hi, hm⟩ := D.exists_rescale ha
    exact ⟨E, D.isMaximal_of_same_image_of_rescale hD ha E hi, hi, hm⟩
  rw [smul_smul, hs] at h
  exact ⟨v, hv, h⟩

end Thurston
