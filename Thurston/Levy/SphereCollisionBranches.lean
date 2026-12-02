module

public import Thurston.Levy.SphereClusterParent
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! # Immediate branches of the stable marked sphere at a root chart -/

open Set

namespace Thurston

/-- If all labelled triples occur among the normalisations, a collision
block with at least two labels is exactly the cluster of its first
component away from the chosen root. -/
theorem exists_rootedSphereCluster_eq_collision_block
    {V J X : Type*} [Finite J] (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (s t : X), ∃ k : J, u i k ≠ s ∧ u i k ≠ t)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k)
    (root : V) (p : X) (i j : J) (hij : i ≠ j)
    (hi : u root i = p) (hj : u root j = p) :
    ∃ v : V, v ≠ root ∧ a root v = p ∧
      rootedSphereCluster u a root v = {k | u root k = p} := by
  classical
  let S : Set J := {k | u root k = p}
  let L (v : V) := rootedSphereCluster u a root v
  have hpair (j' : J) (hj' : u root j' = p) (hne : i ≠ j') :
      ∃ v : V, v ≠ root ∧ a root v = p ∧ i ∈ L v ∧ j' ∈ L v ∧ L v ⊆ S := by
    obtain ⟨k, hk, -⟩ := hthree root p p
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    have hjk : j' ≠ k := fun e => hk (e ▸ hj')
    obtain ⟨v, hvij, hvik, hvjk⟩ := hfull i j' k hne hik hjk
    have hvr : v ≠ root := fun e => hvij (e.symm ▸ hi.trans hj'.symm)
    have hAtt : a root v = p := by
      by_cases he : u v i = a v root
      · have hd : u v j' ≠ a v root := fun e => hvij (he.trans e.symm)
        exact (hbranch v root hvr hd : u root j' = a root v).symm.trans hj'
      · exact (hbranch v root hvr he : u root i = a root v).symm.trans hi
    have hK : u v k = a v root := by
      by_contra hne'
      exact hk ((hbranch v root hvr hne' : u root k = a root v).trans hAtt)
    refine ⟨v, hvr, hAtt, hvik ∘ (fun e => e.trans hK.symm),
      hvjk ∘ (fun e => e.trans hK.symm), ?_⟩
    exact fun l hl => (hbranch v root hvr hl : u root l = a root v).trans hAtt
  obtain ⟨v₀, hv₀, ha₀, hv₀i, -, hv₀S⟩ := hpair j hj hij
  let P (n : ℕ) : Prop := ∃ v : V, v ≠ root ∧ a root v = p ∧
    i ∈ L v ∧ L v ⊆ S ∧ (L v).ncard = n
  have hP : P (L v₀).ncard := ⟨v₀, hv₀, ha₀, hv₀i, hv₀S, rfl⟩
  obtain ⟨v, hv, ha, hvi, hvS, hvMax⟩ :=
    Nat.findGreatest_spec (P := P) (ncard_le_ncard hv₀S) hP
  refine ⟨v, hv, ha, subset_antisymm hvS ?_⟩
  intro j' hj'
  by_cases hne : i = j'
  · exact hne ▸ hvi
  obtain ⟨w, hw, haw, hwi, hwj, hwS⟩ := hpair j' hj' hne
  by_cases he : w = v
  · exact he ▸ hwj
  rcases rootedSphereCluster_laminar u a hbranch hcompat hthree hw hv he with hwv | hvw | hd
  · exact hwv.subset hwj
  · have hn : Nat.findGreatest P S.ncard < (L w).ncard := hvMax ▸ ncard_lt_ncard hvw
    exact (Nat.findGreatest_is_greatest hn (ncard_le_ncard hwS) ⟨w, hw, haw, hwi, hwS, rfl⟩).elim
  · exact (Set.disjoint_left.1 hd hwi hvi).elim

end Thurston
