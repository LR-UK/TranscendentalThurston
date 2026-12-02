module

public import Thurston.Levy.CapComplementTopology

@[expose] public section

/-! # Closed outward caps and the open bordered core -/

open Set Topology

namespace Thurston

/-- If each component of the core boundary has its outward disc, the
interior of the core together with the closed discs still fills the surface. -/
theorem interior_union_closed_outward_caps_eq_univ
    {X I : Type*} [TopologicalSpace X] {K : Set X} {D : I → Set X}
    (hK : IsClosed K) (hcover : K ∪ ⋃ i, D i = univ)
    (hfront : frontier K ⊆ ⋃ i, frontier (D i)) :
    interior K ∪ ⋃ i, closure (D i) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ K ∪ ⋃ i, D i := hcover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · by_cases hx' : x ∈ interior K
    · exact Or.inl hx'
    · have hxF : x ∈ frontier K := ⟨hK.closure_eq.symm ▸ hx, hx'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hfront hxF)
      exact Or.inr (mem_iUnion.2 ⟨i, frontier_subset_closure hi⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact Or.inr (mem_iUnion.2 ⟨i, subset_closure hi⟩)

/-- The closed caps lie outside the open core, including their
boundary circles. -/
theorem disjoint_interior_closed_outward_cap
    {X : Type*} [TopologicalSpace X] {K D : Set X}
    (hout : Disjoint D K) (hfront : frontier D ⊆ frontier K) :
    Disjoint (interior K) (closure D) := by
  rw [closure_eq_self_union_frontier]
  apply Set.disjoint_union_right.2
  refine ⟨hout.symm.mono_left interior_subset, ?_⟩
  exact Set.disjoint_left.2 fun x hx hy => (hfront hy).2 hx

/-- Disjoint open outward caps with disjoint boundary circles
also have disjoint closures. -/
theorem pairwise_disjoint_closed_outward_caps
    {X I : Type*} [TopologicalSpace X] {K : Set X} {D : I → Set X}
    (hout : ∀ i, Disjoint (D i) K)
    (hfront : ∀ i, frontier (D i) ⊆ K)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hB : Pairwise fun i j => Disjoint (frontier (D i)) (frontier (D j))) :
    Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)) := by
  intro i j hij
  rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier (D j)]
  exact Set.disjoint_union_left.2
    ⟨Set.disjoint_union_right.2 ⟨hD hij, (hout i).mono_right (hfront j)⟩,
      Set.disjoint_union_right.2 ⟨(hout j).symm.mono_left (hfront i), hB hij⟩⟩

end Thurston
