module

public import Thurston.Levy.SphereSimultaneousPlacement
public import Thurston.Levy.SphereMarkedAttachments
public import Thurston.Levy.SphereClusterParent
public import Thurston.Levy.CollapsingChartContainment

@[expose] public section

/-! # The marked attachment system and compact placements of a sphere degeneration -/

open Set Filter Topology Function
open scoped Matrix MatrixGroups

namespace Thurston

/-- From compatible Möbius transitions between finitely many distinct
limiting charts, extract one common subsequence with reciprocal marked
attachments and simultaneous disjoint compact placements. -/
theorem exists_subseq_sphere_marked_attachments_and_placement
    {V J X : Type*} [Finite V] [TopologicalSpace X]
    (H : ℕ → V → OnePoint ℂ ≃ₜ X)
    (C : ℕ → V → V → SL(2, ℂ)) (x : ℕ → V → J → OnePoint ℂ)
    (u : V → J → OnePoint ℂ)
    (hH : ∀ n i j z, H n j ((C n i j : GL (Fin 2) ℂ) • z) = H n i z)
    (hC : ∀ n i j k, (C n i j : GL (Fin 2) ℂ) • x n i k = x n j k)
    (hx : ∀ i k, Tendsto (fun n => x n i k) atTop (𝓝 (u i k)))
    (hne : ∀ i j, i ≠ j → ¬ ∀ k l, u i k = u i l ↔ u j k = u j l)
    (hthree : ∀ (i : V) (s t : OnePoint ℂ), ∃ k : J, u i k ≠ s ∧ u i k ≠ t) :
    ∃ (σ : ℕ → ℕ) (a : V → V → OnePoint ℂ), StrictMono σ ∧
      (∀ i j, i ≠ j → a i j ∈ range (u i)) ∧
      (∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → a j i ≠ a j k → a k i = a k j) ∧
      (∀ i j, i ≠ j → ∀ (K U : Set (OnePoint ℂ)), IsCompact K → a i j ∉ K →
        U ∈ 𝓝 (a j i) → ∀ᶠ n in atTop, MapsTo (fun z => (H (σ n) j).symm (H (σ n) i z)) K U) ∧
      ∀ (K : V → Set (OnePoint ℂ)), (∀ i, IsCompact (K i)) →
        (∀ i, Disjoint (K i) (range (u i))) →
        ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (H (σ n) i '' K i) (H (σ n) j '' K j) := by
  obtain ⟨σ, c, B, hσ, -, hB, hlim⟩ :=
    exists_subseq_projective_sphere_matrix_family_limit
      (J := V × V) (fun n ij => C n ij.1 ij.2)
  let g (n : ℕ) (i j : V) (z : OnePoint ℂ) := (C (σ n) i j : GL (Fin 2) ℂ) • z
  have hg (n : ℕ) (i j : V) (z : OnePoint ℂ) : H (σ n) j (g n i j z) = H (σ n) i z :=
    hH (σ n) i j z
  have hcomp (n : ℕ) (i j k : V) (z : OnePoint ℂ) : g n j k (g n i j z) = g n i k z := by
    apply (H (σ n) k).injective
    rw [hg, hg, hg]
  have hrev (n : ℕ) (i j : V) (z : OnePoint ℂ) :
      g n j i z = (C (σ n) i j : GL (Fin 2) ℂ)⁻¹ • z := by
    apply (H (σ n) i).injective
    rw [hg, ← hg n i j, show g n i j ((C (σ n) i j : GL (Fin 2) ℂ)⁻¹ • z) = z
      from smul_inv_smul _ _]
  have hpair (i j : V) (hij : i ≠ j) : ∃ a b : OnePoint ℂ,
      (∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (v : ℕ → OnePoint ℂ) {v₀ : OnePoint ℂ},
        Tendsto v atTop (𝓝 v₀) → v₀ ≠ a →
          Tendsto (fun n => g (τ n) i j (v n)) atTop (𝓝 b)) ∧
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (v : ℕ → OnePoint ℂ) {v₀ : OnePoint ℂ},
        Tendsto v atTop (𝓝 v₀) → v₀ ≠ b →
          Tendsto (fun n => g (τ n) j i (v n)) atTop (𝓝 a) := by
    obtain ⟨a, b, hf, hr, -⟩ := exists_disjoint_sphere_cores_of_different_collision_partitions
      (fun n => C (σ n) i j) (fun n => c n (i, j)) (hB (i, j)) (hlim (i, j))
      (fun n => x (σ n) i) (fun n => x (σ n) j) (u i) (u j) (fun n => hC (σ n) i j)
      (fun k => (hx i k).comp hσ.tendsto_atTop) (fun k => (hx j k).comp hσ.tendsto_atTop)
      (hne i j hij)
    refine ⟨a, b, hf, fun τ hτ v v₀ hv hv₀ => ?_⟩
    simpa only [hrev] using hr τ hτ v hv hv₀
  obtain ⟨a, ha, hb, hc, hd⟩ := exists_marked_attachment_system_of_collapsing_transitions
    OnePoint.infty g (fun n => x (σ n)) u (fun i k => (hx i k).comp hσ.tendsto_atTop)
    (fun n => hC (σ n)) hcomp hthree hpair
  have hcontain (i j : V) (hij : i ≠ j) (K U : Set (OnePoint ℂ))
      (hK : IsCompact K) (havoid : a i j ∉ K) (hU : U ∈ 𝓝 (a j i)) :
      ∀ᶠ n in atTop, MapsTo (fun z => (H (σ n) j).symm (H (σ n) i z)) K U := by
    have heq (n : ℕ) (z : OnePoint ℂ) : (H (σ n) j).symm (H (σ n) i z) = g n i j z :=
      (Homeomorph.symm_apply_eq _).2 (hg n i j z).symm
    simpa only [heq] using eventually_mapsTo_compact_of_collapse_off_exceptional
      (fun n => g n i j) (hd i j hij) hK havoid hU
  refine ⟨σ, a, hσ, ha, hb, hc, hcontain, fun K hK hDis => ?_⟩
  apply eventually_pairwise_disjoint_chart_cores (fun n i => H (σ n) i '' K i)
  intro i j hij
  have hAvoid (i j : V) (hij : i ≠ j) : a i j ∉ K i := fun h =>
    Set.disjoint_left.1 (hDis i) h (ha i j hij)
  have hevent := eventually_disjoint_image_of_collapse_off_exceptional (fun n => g n i j)
    (hd i j hij) (hK i) (hK j) (hAvoid i j hij) (hAvoid j i hij.symm)
  filter_upwards [hevent] with n hn
  apply Set.disjoint_left.2
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have ht' : g n i j s = t := (H (σ n) j).injective ((hg n i j s).trans he.symm)
  exact Set.disjoint_left.1 hn ⟨s, hs, ht'⟩ ht

end Thurston
