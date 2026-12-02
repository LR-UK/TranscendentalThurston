module

public import Thurston.Levy.SphereProjectiveDegeneration

@[expose] public section

/-! # Invertible projective limits of coordinate changes -/

open Set Filter Topology Matrix
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

noncomputable section
namespace Thurston

/-- If the rescaled limit of the coordinate changes is invertible, it
carries each limiting marked point to its limit in the other chart. -/
theorem tendsto_smul_of_invertible_sphere_matrix_limit
    {C : ℕ → GL (Fin 2) ℂ} {c : ℕ → ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.det ≠ 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B))
    {x : ℕ → ℙ ℂ (Fin 2 → ℂ)} {y : ℙ ℂ (Fin 2 → ℂ)}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => C n • x n) atTop (𝓝 (GeneralLinearGroup.mkOfDetNeZero B hB • y)) := by
  let G := GeneralLinearGroup.mkOfDetNeZero B hB
  have hv : B *ᵥ y.rep ≠ 0 := by
    intro hz
    have ha : B.adjugate *ᵥ (B *ᵥ y.rep) = 0 := by rw [hz, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at ha
    exact (smul_ne_zero hB y.rep_ne_zero) ha
  have hd : y ∈ Projectivization.linearProjectionDomain B.mulVecLin :=
    (Projectivization.mem_linearProjectionDomain_iff B.mulVecLin).2 hv
  have he : Projectivization.linearProjection B.mulVecLin y = G • y := by
    conv_lhs => rw [← Projectivization.mk_rep y]
    conv_rhs => rw [← Projectivization.mk_rep y, Projectivization.smul_mk]
    rw [Projectivization.linearProjection_mk _ _ hv] <;> rfl
  simpa only [he] using Projectivization.tendsto_smul_of_tendsto_smul_coe hlim hx hd

end Thurston
