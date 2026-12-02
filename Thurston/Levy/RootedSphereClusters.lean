module

public import Mathlib.Data.Set.Lattice.Disjoint

@[expose] public section

/-! # Rooted clusters of a compatible family of marked sphere charts -/

open Set

namespace Thurston

/-- A branch at a chart is the set of labels whose positions are the
specified attachment point. -/
def sphereAttachmentBlock {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (i j : V) : Set J := {k | u i k = a i j}

/-- The labels of the component and its descendants, as seen from a
root, lie outside the attachment block pointing towards that root. -/
def rootedSphereCluster {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (root i : V) : Set J := (sphereAttachmentBlock u a i root)ᶜ

/-- A direction separated from the root at chart `j` contains the
rooted cluster of the chart `i` in that direction. -/
theorem rootedSphereCluster_subset_attachmentBlock_of_distinct
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    {root i j : V} (hi : i ≠ root) (hj : j ≠ root) (hij : i ≠ j)
    (hne : a j i ≠ a j root) :
    rootedSphereCluster u a root i ⊆ sphereAttachmentBlock u a j i := by
  have he : a i root = a i j := hcompat root j i hj.symm hij.symm hi.symm hne.symm
  intro k hk
  have hk' : k ∈ (sphereAttachmentBlock u a i j)ᶜ := by
    change u i k ≠ a i root at hk
    change u i k ≠ a i j
    exact he ▸ hk
  exact hbranch i j hij hk'

/-- A direction separated from the root gives strict nesting of the two
rooted clusters. -/
theorem rootedSphereCluster_ssubset_of_distinct_attachment
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j : V} (hi : i ≠ root) (hj : j ≠ root) (hij : i ≠ j)
    (hne : a j i ≠ a j root) :
    rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root j := by
  have hsub := rootedSphereCluster_subset_attachmentBlock_of_distinct u a hbranch hcompat hi hj hij hne
  have hsub' : sphereAttachmentBlock u a j i ⊆ rootedSphereCluster u a root j := by
    intro k hk
    change u j k = a j i at hk
    change u j k ≠ a j root
    exact hk.trans_ne hne
  obtain ⟨k, hk₁, hk₂⟩ := hthree j (a j root) (a j i)
  refine (hsub.trans hsub').ssubset_of_ne fun hEq => ?_
  exact hk₂ (hsub (hEq.symm ▸ hk₁))

/-- Reciprocal collapsing transitions and compatibility of attachment
points force the non-root clusters to be nested or disjoint. Strict
nesting records a direction away from the root. -/
theorem rootedSphereCluster_laminar
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {root i j : V} (hi : i ≠ root) (hj : j ≠ root) (hij : i ≠ j) :
    rootedSphereCluster u a root i ⊂ rootedSphereCluster u a root j ∨
      rootedSphereCluster u a root j ⊂ rootedSphereCluster u a root i ∨
      Disjoint (rootedSphereCluster u a root i) (rootedSphereCluster u a root j) := by
  by_cases he : a j i = a j root
  · by_cases he' : a i j = a i root
    · right
      right
      refine Set.disjoint_left.2 fun k hk hl => ?_
      have hk' : k ∈ (sphereAttachmentBlock u a i j)ᶜ := by
        change u i k ≠ a i root at hk
        change u i k ≠ a i j
        exact he'.symm ▸ hk
      have hk'' : u j k = a j i := hbranch i j hij hk'
      exact hl (hk''.trans he)
    · exact Or.inr (Or.inl (rootedSphereCluster_ssubset_of_distinct_attachment
        u a hbranch hcompat hthree hj hi hij.symm he'))
  · exact Or.inl (rootedSphereCluster_ssubset_of_distinct_attachment
      u a hbranch hcompat hthree hi hj hij he)

end Thurston
