module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.ClusterPt

@[expose] public section

/-! # Local connectivity around removed points -/

open Set Topology

namespace Thurston

/-- Removing points from a connected space does not disconnect its
remaining open dense set if each removed point has a neighbourhood in
which the remaining points are preconnected. -/
theorem isPreconnected_of_open_dense_local_compl
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {S : Set X}
    (hS : IsOpen S) (hSd : Dense S)
    (hlocal : ∀ x ∉ S, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ IsPreconnected (B ∩ S)) :
    IsPreconnected S := by
  intro a b ha hb hsub hna hnb
  by_contra hN
  let A := S ∩ a
  let B := S ∩ b
  have hAo : IsOpen A := hS.inter ha
  have hBo : IsOpen B := hS.inter hb
  have hSAB : A ∪ B = S := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  have hc : closure A ∪ closure B = univ := by
    rw [← closure_union, hSAB, hSd.closure_eq]
  have hd : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    by_cases hx : x ∈ S
    · have hx' : x ∈ A ∪ B := hSAB.symm ▸ hx
      rcases hx' with hx' | hx'
      · obtain ⟨y, hyA, hyB⟩ := mem_closure_iff_nhds.1 hxB A (hAo.mem_nhds hx')
        exact hN ⟨y, hyA.1, hyA.2, hyB.2⟩
      · obtain ⟨y, hyB, hyA⟩ := mem_closure_iff_nhds.1 hxA B (hBo.mem_nhds hx')
        exact hN ⟨y, hyA.1, hyA.2, hyB.2⟩
    · obtain ⟨U, hUo, hxU, hU⟩ := hlocal x hx
      obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.1 hxA U (hUo.mem_nhds hxU)
      obtain ⟨z, hzU, hzB⟩ := mem_closure_iff_nhds.1 hxB U (hUo.mem_nhds hxU)
      obtain ⟨w, hw, hwab⟩ := hU a b ha hb (inter_subset_right.trans hsub)
        ⟨y, ⟨hyU, hyA.1⟩, hyA.2⟩ ⟨z, ⟨hzU, hzB.1⟩, hzB.2⟩
      exact hN ⟨w, hw.2, hwab⟩
  have hcov : (univ : Set X) ⊆ (closure B)ᶜ ∪ (closure A)ᶜ := by
    intro x _
    by_cases hx : x ∈ closure A
    · exact Or.inl fun h => Set.disjoint_left.1 hd hx h
    · exact Or.inr hx
  obtain ⟨a₀, ha₀⟩ := hna
  obtain ⟨b₀, hb₀⟩ := hnb
  obtain ⟨x, -, hxB, hxA⟩ := isPreconnected_univ _ _
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hcov
    ⟨a₀, mem_univ _, fun h => Set.disjoint_left.1 hd (subset_closure ha₀) h⟩
    ⟨b₀, mem_univ _, fun h => Set.disjoint_left.1 hd h (subset_closure hb₀)⟩
  exact (hc.symm ▸ mem_univ x : x ∈ closure A ∪ closure B).elim hxA hxB

end Thurston
