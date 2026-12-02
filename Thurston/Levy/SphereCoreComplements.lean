module

public import Thurston.Levy.SphereAttachmentParent
public import Thurston.Levy.ReversedParentDirection
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

/-! # Points outside the compact cores of marked sphere charts -/

open Set Function
namespace Thurston

/-- Outside the placed cores, a point lies either near a single marked
end or at the intersection of the two neighbourhoods of a node. -/
theorem mem_marked_end_or_node_of_outside_sphere_cores
    {V J X Y : Type*} [Finite J] [TopologicalSpace X] [TopologicalSpace Y]
    (u : V → J → X) (a : V → V → X) (root : V)
    (hmark : ∀ i j, i ≠ j → a i j ∈ range (u i))
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hcompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      a j i ≠ a j k → a k i = a k j)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k)
    (H : V → X ≃ₜ Y) (U : V → X → Set X) {y : Y}
    (hy : ∀ i, y ∉ H i '' (⋃ k, U i (u i k))ᶜ) :
    (∃ i k, (∀ l, u i l = u i k → l = k) ∧ y ∈ H i '' U i (u i k)) ∨
      ∃ i j, sphereAttachmentAdjacent u a i j ∧
        y ∈ H i '' U i (a i j) ∩ H j '' U j (a j i) := by
  classical
  have hU (i : V) : ∃ k, (H i).symm y ∈ U i (u i k) := by
    by_contra! h
    have hz : (H i).symm y ∈ (⋃ k, U i (u i k))ᶜ := fun hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact h k hk
    exact hy i ⟨_, hz, (H i).apply_symm_apply y⟩
  choose k hk using hU
  by_cases hEnd : ∃ i, ∀ l, u i l = u i (k i) → l = k i
  · obtain ⟨i, hi⟩ := hEnd
    exact Or.inl ⟨i, k i, hi, _, hk i, (H i).apply_symm_apply y⟩
  · right
    have hPair (i : V) : ∃ l, u i l = u i (k i) ∧ l ≠ k i := by
      by_contra! hh
      exact hEnd ⟨i, hh⟩
    have hAdj (i : V) : ∃ j, sphereAttachmentAdjacent u a i j ∧ a i j = u i (k i) := by
      obtain ⟨l, hl, hne⟩ := hPair i
      exact (existsUnique_sphereAttachmentAdjacent_of_collision u a hbranch hcompat hthree hfull
        i (u i (k i)) l (k i) hne hl rfl).exists
    choose d hd using hAdj
    obtain ⟨p, rank, -, -, hRank, hParent⟩ := exists_geometric_parent_of_marked_sphere_attachments
      u a root hmark hbranch hcompat hthree hfull
    have hdir (i : V) : (i ≠ root ∧ d i = p i) ∨ (d i ≠ root ∧ p (d i) = i) := by
      simpa only [eq_comm (a := p i) (b := d i)] using (hParent i (d i)).1 (hd i).1
    obtain ⟨i, hi⟩ := exists_reversed_parent_direction root p d rank hRank hdir
    refine ⟨i, d i, (hd i).1, ⟨⟨_, ?_, (H i).apply_symm_apply y⟩,
      ⟨_, ?_, (H (d i)).apply_symm_apply y⟩⟩⟩
    · rw [(hd i).2]
      exact hk i
    · have he := (hd (d i)).2
      rw [hi] at he
      rw [he]
      exact hk (d i)


/-- Finitely many prescribed open windows on marked components can be
refined by one choice of neighbourhood at every limiting point. -/
theorem exists_refining_sphere_core_neighbourhoods
    {V I X : Type*} [Finite I] [TopologicalSpace X]
    (component : I → V) (centre : I → X) (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hCentre : ∀ i, centre i ∈ U i) :
    ∃ W : V → X → Set X, (∀ v x, IsOpen (W v x) ∧ x ∈ W v x) ∧
      ∀ i, W (component i) (centre i) ⊆ U i := by
  classical
  let W (v : V) (x : X) : Set X :=
    ⋂ i : {i : I // component i = v ∧ centre i = x}, U i.1
  refine ⟨W, fun v x => ⟨?_, ?_⟩, fun i => ?_⟩
  · exact isOpen_iInter_of_finite (fun i => hU i.1)
  · apply mem_iInter.2
    intro i
    simpa only [i.2.2] using hCentre i.1
  · exact iInter_subset (fun j : {j : I // component j = component i ∧ centre j = centre i} => U j.1) ⟨i, rfl, rfl⟩

end Thurston
