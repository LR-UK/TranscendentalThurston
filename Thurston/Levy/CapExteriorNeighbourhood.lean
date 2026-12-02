module

public import Thurston.Levy.CapComplementTopology

@[expose] public section

/-! # A cap fills the exterior side of a collared core boundary -/

open Set Filter Topology
namespace Thurston

/-- Near a collared boundary point the outside of the core is locally
connected on that side. An outward cap touching that point fills the
whole local outside, as its frontier is contained in the core. -/
theorem union_outward_cap_mem_nhds_of_preconnected_exterior
    {X : Type*} [TopologicalSpace X] {D K : Set X} {x : X}
    (hD : IsOpen D) (hDK : Disjoint D K) (hf : frontier D ⊆ K)
    (hx : x ∈ frontier D)
    (hside : ∃ W ∈ 𝓝 x, IsPreconnected (W \ K)) :
    K ∪ D ∈ 𝓝 x := by
  obtain ⟨W, hW, hconn⟩ := hside
  obtain ⟨y, hyW, hyD⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hx) W hW
  have hy : y ∈ W \ K := ⟨hyW, fun hyK => Set.disjoint_left.1 hDK hyD hyK⟩
  have hWD : W \ K ⊆ D := hconn.subset_of_closure_inter_subset hD
    ⟨y, hy, hyD⟩ fun z hz => by
      by_contra hzD
      have hzf : z ∈ frontier D := by
        rw [frontier, hD.interior_eq]
        exact ⟨hz.1, hzD⟩
      exact hz.2.2 (hf hzf)
  apply mem_of_superset hW
  intro z hz
  by_cases hzK : z ∈ K
  · exact Or.inl hzK
  · exact Or.inr (hWD ⟨hz, hzK⟩)

end Thurston
