module

public import Thurston.Levy.SphereConfigurationLimits
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

@[expose] public section

/-! # Joint subsequential limits in every normalising triple coordinate -/

open Set Filter Topology Function
open scoped Classical MatrixGroups

namespace Thurston

/-- The labelled configurations in finitely many triple-normalised
coordinates have a simultaneous subsequential limit. Each normalising
triple is retained as zero, one and infinity in its own chart. -/
theorem exists_common_subseq_of_sphere_triple_normalisations
    {J T : Type*} [Finite J] [Finite T]
    (x : ℕ → J → OnePoint ℂ) (hx : ∀ n, Injective (x n))
    (trip : T → Fin 3 ↪ J) :
    ∃ (g : ℕ → T → PSL(2, ℂ)) (σ : ℕ → ℕ) (w : T → J → OnePoint ℂ),
      StrictMono σ ∧
      (∀ n t a, g n t • x n (trip t a) = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) a) ∧
      (∀ t j, Tendsto (fun n => g (σ n) t • x (σ n) j) atTop (𝓝 (w t j))) ∧
      ∀ t a, w t (trip t a) = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) a := by
  have h (n : ℕ) (t : T) : ∃ g : PSL(2, ℂ),
      ∀ a, g • x n (trip t a) = (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) a := by
    let b : Fin 3 → OnePoint ℂ := x n ∘ trip t
    have hb : Injective b := (hx n).comp (trip t).injective
    obtain ⟨g, hg, -⟩ := OnePoint.existsUnique_psl_smul_zeroOneInftyTriple_eq hb
    refine ⟨g⁻¹, fun a => ?_⟩
    have ha := congrFun hg a
    change g • (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) a = x n (trip t a) at ha
    rw [← ha, inv_smul_smul]
  choose g hg using h
  obtain ⟨u, σ, hσ, hu⟩ := exists_tendsto_sphereConfiguration_subseq
    (J := T × J) (fun n tj => g n tj.1 • x n tj.2)
  let w (t : T) (j : J) := u (t, j)
  refine ⟨g, σ, w, hσ, hg, fun t j => hu (t, j), fun t a => ?_⟩
  apply tendsto_nhds_unique (hu (t, trip t a))
  simpa only [hg] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (OnePoint.zeroOneInftyTriple ℂ : Fin 3 → OnePoint ℂ) a)
      atTop (𝓝 _))

end Thurston
