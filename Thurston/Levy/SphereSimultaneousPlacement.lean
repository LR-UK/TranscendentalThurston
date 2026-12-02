module

public import Thurston.Levy.SphereCollisionPlacement
public import Thurston.Levy.SphereProjectiveFamily
public import Thurston.Levy.AttachmentCompatibility

@[expose] public section

/-! # Simultaneous placement of the compact cores of marked sphere charts -/

open Set Filter Topology Function
open scoped Matrix MatrixGroups

namespace Thurston

/-- Finitely many normalised sphere charts with different limiting marked
partitions admit simultaneous disjoint compact placements in the same
moving sphere, after taking one common subsequence. -/
theorem exists_subseq_simultaneous_sphere_core_placement
    {V J X : Type*} [Finite V] [TopologicalSpace X]
    (H : ℕ → V → OnePoint ℂ ≃ₜ X)
    (C : ℕ → V → V → SL(2, ℂ)) (x : ℕ → V → J → OnePoint ℂ)
    (u : V → J → OnePoint ℂ)
    (hH : ∀ n i j z, H n j ((C n i j : GL (Fin 2) ℂ) • z) = H n i z)
    (hC : ∀ n i j k, (C n i j : GL (Fin 2) ℂ) • x n i k = x n j k)
    (hx : ∀ i k, Tendsto (fun n => x n i k) atTop (𝓝 (u i k)))
    (hne : ∀ i j, i ≠ j → ¬ ∀ k l, u i k = u i l ↔ u j k = u j l) :
    ∃ (σ : ℕ → ℕ) (a b : V → V → OnePoint ℂ), StrictMono σ ∧
      ∀ (K : V → Set (OnePoint ℂ)), (∀ i, IsCompact (K i)) →
        (∀ i j, i ≠ j → a i j ∉ K i ∧ b i j ∉ K j) →
        ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (H (σ n) i '' K i) (H (σ n) j '' K j) := by
  classical
  obtain ⟨σ, c, B, hσ, -, hB, hlim⟩ :=
    exists_subseq_projective_sphere_matrix_family_limit
      (J := V × V) (fun n ij => C n ij.1 ij.2)
  have hpair (i j : V) (hij : i ≠ j) : ∃ a b : OnePoint ℂ,
      ∀ {K L : Set (OnePoint ℂ)}, IsCompact K → IsCompact L → a ∉ K → b ∉ L →
        ∀ᶠ n in atTop, Disjoint ((fun z => (C (σ n) i j : GL (Fin 2) ℂ) • z) '' K) L := by
    obtain ⟨a, b, -, -, hK⟩ := exists_disjoint_sphere_cores_of_different_collision_partitions
      (fun n => C (σ n) i j) (fun n => c n (i, j)) (hB (i, j)) (hlim (i, j))
      (fun n => x (σ n) i) (fun n => x (σ n) j) (u i) (u j) (fun n => hC (σ n) i j)
      (fun k => (hx i k).comp hσ.tendsto_atTop) (fun k => (hx j k).comp hσ.tendsto_atTop)
      (hne i j hij)
    exact ⟨a, b, hK⟩
  let a (i j : V) := if hij : i ≠ j then (hpair i j hij).choose else OnePoint.infty
  let b (i j : V) := if hij : i ≠ j then (hpair i j hij).choose_spec.choose else OnePoint.infty
  refine ⟨σ, a, b, hσ, fun K hK hab => ?_⟩
  apply eventually_pairwise_disjoint_chart_cores (fun n i => H (σ n) i '' K i)
  intro i j hij
  obtain ⟨ha, hb⟩ := hab i j hij
  dsimp only [a, b] at ha hb
  rw [dif_pos hij] at ha hb
  filter_upwards [(hpair i j hij).choose_spec.choose_spec (hK i) (hK j) ha hb] with n hn
  apply Set.disjoint_left.2
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have ht' : (C (σ n) i j : GL (Fin 2) ℂ) • s = t :=
    (H (σ n) j).injective ((hH (σ n) i j s).trans he.symm)
  exact Set.disjoint_left.1 hn ⟨s, hs, ht'⟩ ht

end Thurston
