module

public import Thurston.Levy.SphereProjectiveDegeneration

@[expose] public section

/-! # Simultaneous projective limits for a finite family of transitions -/

open Set Filter Metric Topology Matrix
open scoped Matrix MatrixGroups Matrix.Norms.Elementwise LinearAlgebra.Projectivization

noncomputable section
namespace Thurston

/-- All the transition matrices in a finite family can be normalised on one
common subsequence, with every limit matrix nonzero. -/
theorem exists_subseq_projective_sphere_matrix_family_limit
    {J : Type*} [Finite J] (C : ℕ → J → GL (Fin 2) ℂ) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → J → ℂ) (B : J → Matrix (Fin 2) (Fin 2) ℂ),
      StrictMono σ ∧ (∀ n j, c n j ≠ 0) ∧ (∀ j, B j ≠ 0) ∧
      ∀ j, Tendsto (fun n => c n j • (C (σ n) j : Matrix (Fin 2) (Fin 2) ℂ))
        atTop (𝓝 (B j)) := by
  let A (n : ℕ) (j : J) : Matrix (Fin 2) (Fin 2) ℂ := C n j
  let a (n : ℕ) (j : J) : ℂ := (‖A n j‖ : ℂ)⁻¹
  have ha (n : ℕ) (j : J) : ‖A n j‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero (C n j))
  let F (n : ℕ) (j : J) := a n j • A n j
  let S := sphere (0 : Matrix (Fin 2) (Fin 2) ℂ) 1
  have hF (n : ℕ) : F n ∈ Set.pi univ (fun _ : J => S) := by
    intro j _
    change a n j • A n j ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_smul]
    change ‖(‖A n j‖ : ℂ)⁻¹‖ * ‖A n j‖ = 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (ha n j)]
  have hc : IsCompact (Set.pi univ (fun _ : J => S)) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  obtain ⟨B, hB, σ, hσ, hlim⟩ := hc.tendsto_subseq hF
  refine ⟨σ, a ∘ σ, B, hσ, ?_, ?_, fun j => tendsto_pi_nhds.1 hlim j⟩
  · exact fun n j => inv_ne_zero (Complex.ofReal_ne_zero.2 (ha (σ n) j))
  · intro j hzero
    have h : ‖B j‖ = 1 := mem_sphere_zero_iff_norm.1 (hB j (mem_univ j))
    rw [hzero, norm_zero] at h
    exact zero_ne_one h

end Thurston
