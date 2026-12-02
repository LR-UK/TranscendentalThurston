module

public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-! # Allowing singular limits of sphere transition matrices -/

open Set Filter Metric Topology Matrix
open scoped Matrix MatrixGroups Matrix.Norms.Elementwise LinearAlgebra.Projectivization

noncomputable section
namespace Thurston

/-- Nonzero sphere transition matrices have a common projective
subsequence, obtained by normalising their norms. -/
theorem exists_subseq_projective_sphere_matrix_limit
    (C : ℕ → GL (Fin 2) ℂ) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      StrictMono σ ∧ (∀ n, c n ≠ 0) ∧ B ≠ 0 ∧
      Tendsto (fun n => c n • (C (σ n) : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B) := by
  let A (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := C n
  have hA (n : ℕ) : A n ≠ 0 := Units.ne_zero (C n)
  let t (n : ℕ) : ℂ := (‖A n‖ : ℂ)⁻¹
  have ht (n : ℕ) : t n ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA n)))
  have hn (n : ℕ) : t n • A n ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    change ‖(‖A n‖ : ℂ)⁻¹‖ * ‖A n‖ = 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hA n))]
  obtain ⟨B, hB, σ, hσ, hlim⟩ := (isCompact_sphere (0 : Matrix (Fin 2) (Fin 2) ℂ) 1).tendsto_subseq hn
  have hB₀ : B ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.1 hB
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact ⟨σ, t ∘ σ, B, hσ, fun n => ht (σ n), hB₀, hlim⟩

private theorem limit_image_of_rankOne_projective_limit
    {C : ℕ → GL (Fin 2) ℂ} {c : ℕ → ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B))
    {a b : ℙ ℂ (Fin 2 → ℂ)}
    (ha : ∀ w (hw : w ≠ 0), B *ᵥ w = 0 ↔ Projectivization.mk ℂ w hw = a)
    (hb : ∀ w (hw : B *ᵥ w ≠ 0), Projectivization.mk ℂ (B *ᵥ w) hw = b)
    {x : ℕ → ℙ ℂ (Fin 2 → ℂ)} {x₀ : ℙ ℂ (Fin 2 → ℂ)}
    (hx : Tendsto x atTop (𝓝 x₀)) (hn : x₀ ≠ a) :
    Tendsto (fun n => C n • x n) atTop (𝓝 b) := by
  have h₀ : B *ᵥ x₀.rep ≠ 0 := fun h =>
    hn ((Projectivization.mk_rep x₀).symm.trans ((ha _ x₀.rep_ne_zero).1 h))
  have hdom : x₀ ∈ Projectivization.linearProjectionDomain B.mulVecLin :=
    (Projectivization.mem_linearProjectionDomain_iff B.mulVecLin).2 h₀
  have h := Projectivization.tendsto_smul_of_tendsto_smul_coe hlim hx hdom
  have he : Projectivization.linearProjection B.mulVecLin x₀ = b := by
    conv_lhs => rw [← Projectivization.mk_rep x₀]
    rw [Projectivization.linearProjection_mk _ _ h₀]
    exact hb _ h₀
  rwa [he] at h

/-- When the limiting matrix has determinant zero, the transitions
converge to a single projective point away from one exceptional point. -/
theorem exists_exceptional_projective_point_of_singular_sphere_limit
    (C : ℕ → GL (Fin 2) ℂ) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ≠ 0) (hdet : B.det = 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B)) :
    ∃ a b : ℙ ℂ (Fin 2 → ℂ), ∀ (x : ℕ → ℙ ℂ (Fin 2 → ℂ)) {x₀ : ℙ ℂ (Fin 2 → ℂ)},
      Tendsto x atTop (𝓝 x₀) → x₀ ≠ a →
        Tendsto (fun n => C n • x n) atTop (𝓝 b) := by
  obtain ⟨a, b, ha, hb⟩ := Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero hB hdet
  exact ⟨a, b, fun _ _ => limit_image_of_rankOne_projective_limit hlim ha hb⟩

/-- Singular forward and inverse sphere transitions exchange their
exceptional and limiting points. -/
theorem exists_reciprocal_projective_points_of_singular_sphere_limit
    (C : ℕ → SL(2, ℂ)) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ≠ 0) (hdet : B.det = 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B)) :
    ∃ a b : ℙ ℂ (Fin 2 → ℂ),
      ∀ (σ : ℕ → ℕ), StrictMono σ →
        (∀ (x : ℕ → ℙ ℂ (Fin 2 → ℂ)) {x₀ : ℙ ℂ (Fin 2 → ℂ)}, Tendsto x atTop (𝓝 x₀) →
          x₀ ≠ a → Tendsto (fun n => (C (σ n) : GL (Fin 2) ℂ) • x n) atTop (𝓝 b)) ∧
        ∀ (x : ℕ → ℙ ℂ (Fin 2 → ℂ)) {x₀ : ℙ ℂ (Fin 2 → ℂ)}, Tendsto x atTop (𝓝 x₀) →
          x₀ ≠ b → Tendsto (fun n => ((C (σ n))⁻¹ : GL (Fin 2) ℂ) • x n) atTop (𝓝 a) := by
  let D := B.adjugate
  have hD : D ≠ 0 := by
    intro h
    have hh : D.adjugate = B := by
      simpa [D] using (Matrix.adjugate_adjugate B (by simp))
    rw [h, Matrix.adjugate_zero] at hh
    exact hB hh.symm
  have hdetD : D.det = 0 := by simp [D, Matrix.det_adjugate, hdet]
  obtain ⟨a, b, ha, hb⟩ := Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero hB hdet
  obtain ⟨b', a', hb', ha'⟩ := Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero hD hdetD
  have hvec {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A ≠ 0) : ∃ w, A *ᵥ w ≠ 0 := by
    by_contra! hzero
    exact h (Matrix.ext fun i j => by simpa using congrFun (hzero (Pi.single j 1)) i)
  obtain ⟨u, hu⟩ := hvec hB
  obtain ⟨v, hv⟩ := hvec hD
  have hDB : D *ᵥ (B *ᵥ u) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, zero_smul, Matrix.zero_mulVec]
  have hBD : B *ᵥ (D *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mulVec]
  have heqB : b' = b := ((hb' _ hu).1 hDB).symm.trans (hb _ hu)
  have heqA : a' = a := (ha' _ hv).symm.trans ((ha _ hv).1 hBD)
  have hinv : Tendsto (fun n => c n • (((C n : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 D) := by
    have h := (continuous_id.matrix_adjugate.tendsto B).comp hlim
    have he (n : ℕ) : (↑((C n : GL (Fin 2) ℂ)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) =
        (C n : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
      rw [← map_inv]
      exact Matrix.SpecialLinearGroup.coe_inv _
    simpa only [D, Function.comp_def, id_eq, Matrix.adjugate_smul, Fintype.card_fin,
      Nat.reduceSub, pow_one, he] using h
  refine ⟨a, b, fun σ hσ => ⟨?_, ?_⟩⟩
  · exact fun _ _ => limit_image_of_rankOne_projective_limit (hlim.comp hσ.tendsto_atTop) ha hb
  · intro x x₀ hx hne
    exact heqA ▸ limit_image_of_rankOne_projective_limit (hinv.comp hσ.tendsto_atTop)
      hb' ha' hx (heqB.symm ▸ hne)

end Thurston
