module

public import Thurston.Levy.SphereCollisionBranches

@[expose] public section

/-! # Edges between adjacent stable marked sphere charts -/

open Set

namespace Thurston

/-- Adjacent components have complementary label blocks at their
reciprocal attachments. Under the covering condition on the blocks, it
suffices to ask for disjointness. -/
def sphereAttachmentAdjacent {V J X : Type*} (u : V → J → X) (a : V → V → X) (i j : V) : Prop :=
  i ≠ j ∧ Disjoint (sphereAttachmentBlock u a i j) (sphereAttachmentBlock u a j i)

theorem sphereAttachmentAdjacent_comm
    {V J X : Type*} (u : V → J → X) (a : V → V → X) (i j : V) :
    sphereAttachmentAdjacent u a i j ↔ sphereAttachmentAdjacent u a j i :=
  ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem rootedSphereCluster_eq_attachmentBlock_of_adjacent
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    {i j : V} (h : sphereAttachmentAdjacent u a i j) :
    rootedSphereCluster u a i j = sphereAttachmentBlock u a i j := by
  refine subset_antisymm (hbranch j i h.1.symm) ?_
  intro k hk hkj
  exact Set.disjoint_left.1 h.2 hk hkj

/-- Every collision direction has a unique adjacent chart if all
labelled triples occur among the normalisations. -/
theorem existsUnique_sphereAttachmentAdjacent_of_collision
    {V J X : Type*} [Finite J] (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (s t : X), ∃ k : J, u i k ≠ s ∧ u i k ≠ t)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k)
    (root : V) (p : X) (i j : J) (hij : i ≠ j)
    (hi : u root i = p) (hj : u root j = p) :
    ∃! v : V, sphereAttachmentAdjacent u a root v ∧ a root v = p := by
  obtain ⟨v, hv, ha, he⟩ := exists_rootedSphereCluster_eq_collision_block
    u a hbranch hcompat hthree hfull root p i j hij hi hj
  have heB : rootedSphereCluster u a root v = sphereAttachmentBlock u a root v := by
    rw [he, sphereAttachmentBlock, ha]
  have hAdj : sphereAttachmentAdjacent u a root v := by
    refine ⟨hv.symm, ?_⟩
    rw [← heB]
    exact disjoint_compl_left
  refine ⟨v, ⟨hAdj, ha⟩, fun w hw => ?_⟩
  have hwB := rootedSphereCluster_eq_attachmentBlock_of_adjacent u a hbranch hw.1
  have heq : rootedSphereCluster u a root w = rootedSphereCluster u a root v := by
    rw [hwB, heB, sphereAttachmentBlock, sphereAttachmentBlock, hw.2, ha]
  by_contra hne
  rcases rootedSphereCluster_laminar u a hbranch hcompat hthree hw.1.1.symm hv hne with h | h | h
  · exact h.ne heq
  · exact h.ne heq.symm
  · have hi' : i ∈ rootedSphereCluster u a root v := by rw [he]; exact hi
    exact Set.disjoint_left.1 h (heq.symm ▸ hi') hi'

end Thurston
