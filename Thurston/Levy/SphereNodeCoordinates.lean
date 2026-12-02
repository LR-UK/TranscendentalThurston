module

public import Thurston.Levy.SphereMobiusPlumbing
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

@[expose] public section

/-! # Sending the two limiting attachment points to the origins -/

open Filter Function Matrix Topology
open scoped Matrix MatrixGroups

noncomputable section
namespace Thurston

/-- Every point of the Riemann sphere can be sent to zero by a Möbius
transformation with determinant one. -/
theorem exists_sphere_sl_smul_eq_zero (x : OnePoint ℂ) :
    ∃ C : SL(2, ℂ), (C : GL (Fin 2) ℂ) • x = ((0 : ℂ) : OnePoint ℂ) := by
  cases x using OnePoint.rec with
  | infty =>
    let C : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨C, ?_⟩
    rw [OnePoint.smul_infty_eq_ite, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    simp [C]
  | coe x =>
    let C : SL(2, ℂ) := ⟨!![1, -x; 0, 1], by simp [Matrix.det_fin_two]⟩
    refine ⟨C, ?_⟩
    rw [OnePoint.smul_some_eq_ite, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    simp [C]

/-- Recentring the two attachment limits makes the forward and inverse
transitions collapse to zero away from zero in the new sphere coordinates. -/
theorem recentered_sphere_transition_collapse
    (G : ℕ → SL(2, ℂ)) {a b : OnePoint ℂ} (C D : SL(2, ℂ))
    (hC : (C : GL (Fin 2) ℂ) • a = ((0 : ℂ) : OnePoint ℂ))
    (hD : (D : GL (Fin 2) ℂ) • b = ((0 : ℂ) : OnePoint ℂ))
    (hf : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ≠ a →
      Tendsto (fun n => (G n : GL (Fin 2) ℂ) • z n) atTop (𝓝 b))
    (hr : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ≠ b →
      Tendsto (fun n => ((G n)⁻¹ : GL (Fin 2) ℂ) • z n) atTop (𝓝 a)) :
    let H (n : ℕ) := D * G n * C⁻¹
    (∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) →
      z₀ ≠ ((0 : ℂ) : OnePoint ℂ) →
      Tendsto (fun n => (H n : GL (Fin 2) ℂ) • z n) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) ∧
    (∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) →
      z₀ ≠ ((0 : ℂ) : OnePoint ℂ) →
      Tendsto (fun n => ((H n)⁻¹ : GL (Fin 2) ℂ) • z n) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) := by
  intro H
  have hTranslate (K : ℕ → SL(2, ℂ)) {x y : OnePoint ℂ} (A B : SL(2, ℂ))
      (hA : (A : GL (Fin 2) ℂ) • x = ((0 : ℂ) : OnePoint ℂ))
      (hB : (B : GL (Fin 2) ℂ) • y = ((0 : ℂ) : OnePoint ℂ))
      (hK : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ≠ x →
        Tendsto (fun n => (K n : GL (Fin 2) ℂ) • z n) atTop (𝓝 y))
      (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ} (hz : Tendsto z atTop (𝓝 z₀))
      (hn : z₀ ≠ ((0 : ℂ) : OnePoint ℂ)) :
      Tendsto (fun n => ((B * K n * A⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) • z n)
        atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    let A' := (A : GL (Fin 2) ℂ)
    let B' := (B : GL (Fin 2) ℂ)
    have hNe : A'⁻¹ • z₀ ≠ x := by
      intro e
      apply hn
      rw [← hA, ← e, smul_inv_smul]
    have hZ := ((continuous_const_smul (A'⁻¹)).tendsto z₀).comp hz
    have hW := hK _ hZ hNe
    have h := ((continuous_const_smul B').tendsto y).comp hW
    rw [hB] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change B' • ((K n : GL (Fin 2) ℂ) • (A'⁻¹ • z n)) = _
    simp only [A', B', map_mul, map_inv, mul_smul]
  refine ⟨hTranslate G C D hC hD hf, ?_⟩
  intro z z₀ hz hn
  have hInv (n : ℕ) : (H n)⁻¹ = C * (G n)⁻¹ * D⁻¹ := by simp [H, mul_assoc]
  have h := hTranslate (fun n => (G n)⁻¹) D C hD hC hr z hz hn
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ((C * (G n)⁻¹ * D⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) • z n =
    ((H n)⁻¹ : GL (Fin 2) ℂ) • z n
  rw [← map_inv (Matrix.SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ) (H n), hInv]

end Thurston
