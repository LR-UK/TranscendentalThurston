module

public import Thurston.Levy.SphereInvertiblePlacement
public import Thurston.Levy.SphereSingularPlacement

@[expose] public section

/-! # Coordinate placement for distinct limiting marked spheres -/

open Set Filter Topology Function
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

namespace Thurston

/-- An invertible projective limit preserves the full collision
partition of the marked labels in the two sphere charts. -/
theorem same_sphere_collision_partition_of_invertible_limit
    {J : Type*} (C : ℕ → SL(2, ℂ)) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.det ≠ 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B))
    (x y : ℕ → J → OnePoint ℂ) (u v : J → OnePoint ℂ)
    (hxy : ∀ n j, (C n : GL (Fin 2) ℂ) • x n j = y n j)
    (hx : ∀ j, Tendsto (fun n => x n j) atTop (𝓝 (u j)))
    (hy : ∀ j, Tendsto (fun n => y n j) atTop (𝓝 (v j))) :
    ∀ j k, u j = u k ↔ v j = v k := by
  let e := OnePoint.equivProjectivization ℂ
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero B hB
  have he : Continuous e := OnePoint.contMDiff_equivProjectivization.continuous
  have hmove (H : GL (Fin 2) ℂ) (p : OnePoint ℂ) : H • e p = e (H • p) := by
    rw [Equiv.smul_def (OnePoint.equivProjectivization ℂ)]
    exact (e.apply_symm_apply _).symm
  have hlim' : Tendsto (fun n => c n • ((C n : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      atTop (𝓝 B) := hlim
  have hv (j : J) : G • e (u j) = e (v j) := by
    have hl := tendsto_smul_of_invertible_sphere_matrix_limit hB hlim' ((he.tendsto _).comp (hx j))
    have hr : Tendsto (fun n => (C n : GL (Fin 2) ℂ) • e (x n j)) atTop (𝓝 (e (v j))) := by
      simpa only [hmove, hxy, Function.comp_def] using (he.tendsto _).comp (hy j)
    exact tendsto_nhds_unique hl hr
  intro j k
  constructor
  · intro h
    exact e.injective ((hv j).symm.trans ((congrArg (fun z => G • e z) h).trans (hv k)))
  · intro h
    have hh : G • e (u j) = G • e (u k) := (hv j).trans ((congrArg e h).trans (hv k).symm)
    exact e.injective ((MulAction.injective G) hh)

/-- Two limiting marked charts with different collision partitions have
reciprocal attachment points and eventually disjoint compact cores. -/
theorem exists_disjoint_sphere_cores_of_different_collision_partitions
    {J : Type*} (C : ℕ → SL(2, ℂ)) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ≠ 0)
    (hlim : Tendsto (fun n => c n • (C n : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 B))
    (x y : ℕ → J → OnePoint ℂ) (u v : J → OnePoint ℂ)
    (hxy : ∀ n j, (C n : GL (Fin 2) ℂ) • x n j = y n j)
    (hx : ∀ j, Tendsto (fun n => x n j) atTop (𝓝 (u j)))
    (hy : ∀ j, Tendsto (fun n => y n j) atTop (𝓝 (v j)))
    (hne : ¬ ∀ j k, u j = u k ↔ v j = v k) :
    ∃ a b : OnePoint ℂ,
      (∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ},
        Tendsto z atTop (𝓝 z₀) → z₀ ≠ a →
          Tendsto (fun n => (C (σ n) : GL (Fin 2) ℂ) • z n) atTop (𝓝 b)) ∧
      (∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ},
        Tendsto z atTop (𝓝 z₀) → z₀ ≠ b →
          Tendsto (fun n => ((C (σ n))⁻¹ : GL (Fin 2) ℂ) • z n) atTop (𝓝 a)) ∧
      ∀ {K L : Set (OnePoint ℂ)}, IsCompact K → IsCompact L → a ∉ K → b ∉ L →
        ∀ᶠ n in atTop, Disjoint ((fun z => (C n : GL (Fin 2) ℂ) • z) '' K) L := by
  have hdet : B.det = 0 := by
    by_contra h
    exact hne (same_sphere_collision_partition_of_invertible_limit C c h hlim x y u v hxy hx hy)
  exact exists_disjoint_sphere_chart_cores_of_singular_limit C c hB hdet hlim

end Thurston
