module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

/-! # Complementary caps on the outward sides of a compact core -/

open Set Filter Topology Metric

namespace Thurston

/-- An open cap with frontier in the boundary of a bordered core is
disjoint from that core if the core cannot lie on its disc side. -/
theorem disjoint_outward_cap_of_not_subset_closure
    {X : Type*} [TopologicalSpace X] {K D : Set X}
    (hD : IsOpen D) (hK : IsPreconnected (interior K))
    (hKcl : K ⊆ closure (interior K)) (hfront : frontier D ⊆ frontier K)
    (hnot : ¬ K ⊆ closure D) :
    Disjoint D K := by
  have hin : Disjoint (interior K) D := by
    by_contra hn
    have hmeet := not_disjoint_iff_nonempty_inter.1 hn
    have hKD : interior K ⊆ D := hK.subset_of_closure_inter_subset hD hmeet fun x hx => by
      by_contra hnotD
      have hFD : x ∈ frontier D := by
        rw [frontier, hD.interior_eq]
        exact ⟨hx.1, hnotD⟩
      exact (hfront hFD).2 hx.2
    exact hnot (hKcl.trans (closure_mono hKD))
  rw [Set.disjoint_left]
  intro x hxD hxK
  obtain ⟨y, hyD, hyK⟩ := mem_closure_iff_nhds.1 (hKcl hxK) D (hD.mem_nhds hxD)
  exact Set.disjoint_left.1 hin hyK hyD

/-- The closed disc and its circle give the closure and the frontier of
the open cap supplied by an embedded disc. -/
theorem closure_frontier_embedded_disc
    {X : Type*} [TopologicalSpace X] [T2Space X] {e : ℂ → X}
    (he : Continuous e) (hi : InjOn e (closedBall (0 : ℂ) 1))
    (ho : IsOpen (e '' ball (0 : ℂ) 1)) :
    closure (e '' ball (0 : ℂ) 1) = e '' closedBall 0 1 ∧
      frontier (e '' ball (0 : ℂ) 1) = e '' sphere 0 1 := by
  have hcl : closure (e '' ball (0 : ℂ) 1) = e '' closedBall 0 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) 1).image he).isClosed
    · rw [← closure_ball _ one_ne_zero]
      exact image_closure_subset_closure_image he
  refine ⟨hcl, ?_⟩
  rw [frontier, ho.interior_eq, hcl]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    exact le_antisymm hz' (le_of_not_gt fun h => hnot ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, sphere_subset_closedBall hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, hew⟩
    have hwz := hi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hew
    have hw' := mem_ball_zero_iff.1 hw
    rw [hwz, mem_sphere_zero_iff_norm.1 hz] at hw'
    exact (lt_irrefl _ hw')

/-- Connected open caps on the outside of a common core are pairwise
disjoint if their nonempty frontiers are disjoint and lie in the core. -/
theorem pairwise_disjoint_outward_caps
    {X I : Type*} [TopologicalSpace X] (K : Set X) (D : I → Set X)
    (hD : ∀ j, IsOpen (D j)) (hc : ∀ j, IsPreconnected (D j))
    (hout : ∀ j, Disjoint (D j) K) (hfront : ∀ j, frontier (D j) ⊆ K)
    (hne : ∀ j, (frontier (D j)).Nonempty)
    (hsep : Pairwise fun i j => Disjoint (frontier (D i)) (frontier (D j))) :
    Pairwise fun i j => Disjoint (D i) (D j) := by
  intro i j hij
  by_contra hd
  have hmeet := not_disjoint_iff_nonempty_inter.1 hd
  have hsub : D i ⊆ D j :=
    (hc i).subset_of_closure_inter_subset (hD j) hmeet fun x hx => by
      by_contra h
      have hfj : x ∈ frontier (D j) := by
        rw [frontier, (hD j).interior_eq]
        exact ⟨hx.1, h⟩
      exact Set.disjoint_left.1 (hout i) hx.2 (hfront j hfj)
  obtain ⟨x, hx⟩ := hne i
  have hxK := hfront i hx
  have hxcl : x ∈ closure (D j) := closure_mono hsub (frontier_subset_closure hx)
  have hfj : x ∈ frontier (D j) := by
    rw [frontier, (hD j).interior_eq]
    exact ⟨hxcl, fun h => Set.disjoint_left.1 (hout j) h hxK⟩
  exact Set.disjoint_left.1 (hsep hij) hx hfj

/-- A closed core and its finitely many open outward caps fill a connected
surface if their union contains a neighbourhood of every point of the
core boundary. -/
theorem union_outward_caps_eq_univ
    {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]
    (K : Set X) (D : I → Set X) (hK : IsClosed K) (hKne : K.Nonempty)
    (hD : ∀ j, IsOpen (D j)) (hfront : ∀ j, frontier (D j) ⊆ K)
    (hcover : ∀ x ∈ frontier K, K ∪ ⋃ j, D j ∈ 𝓝 x) :
    K ∪ ⋃ j, D j = univ := by
  let U := K ∪ ⋃ j, D j
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with hxK | hxD
    · by_cases hxint : x ∈ interior K
      · exact mem_of_superset (isOpen_interior.mem_nhds hxint)
          (interior_subset.trans subset_union_left)
      · exact hcover x ⟨subset_closure hxK, hxint⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxD
      exact mem_of_superset ((hD i).mem_nhds hi) (subset_iUnion _ i |>.trans subset_union_right)
  have hUC : U = K ∪ ⋃ j, closure (D j) := by
    apply subset_antisymm
    · rintro x (hx | hx)
      · exact Or.inl hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨i, subset_closure hi⟩)
    · rintro x (hx | hx)
      · exact Or.inl hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases hxD : x ∈ D i
        · exact Or.inr (mem_iUnion.2 ⟨i, hxD⟩)
        · apply Or.inl
          apply hfront i
          rw [frontier, (hD i).interior_eq]
          exact ⟨hi, hxD⟩
  have hUc : IsClosed U := hUC.symm ▸ hK.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  exact IsClopen.eq_univ ⟨hUc, hU⟩ (hKne.mono subset_union_left)

end Thurston
