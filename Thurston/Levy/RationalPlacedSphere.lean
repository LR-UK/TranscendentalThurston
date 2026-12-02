module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Topology.DiscFillingHomeomorphism

@[expose] public section

/-! # Genus of a filled component placed in the marked sphere -/

open Set Function Metric Topology Filter LiZhongQC

noncomputable section
namespace Thurston

/-- The outward discs of all the placed boundary circles fill the
marked sphere. Hence the corresponding abstract closed disc filling
is itself a sphere. -/
theorem hasGenus_zero_of_outward_discs_in_sphere
    {I S X : Type*} [Finite I] [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]
    [TopologicalSpace X] [T2Space X] {A : Finset S} {K : Set S} {L : Set X}
    (hS : HasGenus S 0) (core : CollaredBorderedCore (I := I) A K)
    (F : ClosedDiscFilling I X L) (H : L ≃ₜ K)
    (hMatch : ∀ i (x : L), (x : X) ∈ F.boundary i ↔
      (H x : S) ∈ range (fun t => (core.boundary i t : S)))
    (Φ : I → ℂ → S) (hΦ : ∀ i, IsLocalHomeomorph (Φ i))
    (hInj : ∀ i, InjOn (Φ i) (closedBall (0 : ℂ) 1))
    (hOut : ∀ i, Disjoint (Φ i '' ball (0 : ℂ) 1) K)
    (hDisc : Pairwise fun i j => Disjoint (Φ i '' closedBall (0 : ℂ) 1) (Φ j '' closedBall (0 : ℂ) 1))
    (hBoundary : ∀ i, Φ i '' sphere (0 : ℂ) 1 = range (fun t => (core.boundary i t : S))) :
    HasGenus X 0 := by
  let D (i : I) := Φ i '' ball (0 : ℂ) 1
  have hOpen (i : I) : IsOpen (D i) := (hΦ i).isOpenMap _ isOpen_ball
  have hFront (i : I) : frontier (D i) = range (fun t => (core.boundary i t : S)) :=
    (closure_frontier_embedded_disc (hΦ i).continuous (hInj i) (hOpen i)).2.trans (hBoundary i)
  have hCoreFront (i : I) : frontier (D i) ⊆ K := by
    rw [hFront i]
    exact (subset_iUnion (fun j => range (fun t => (core.boundary j t : S))) i).trans
      (core.frontier_eq.symm ▸ core.closed.frontier_subset)
  have hFull : K ∪ ⋃ i, D i = univ := by
    apply union_outward_caps_eq_univ K D core.closed
      (core.pathConnected.nonempty.mono interior_subset) hOpen hCoreFront
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (core.frontier_eq ▸ hx)
    have h := union_outward_cap_mem_nhds_of_preconnected_exterior (hOpen i) (hOut i)
      (hCoreFront i) ((hFront i).symm ▸ hi) (core.exterior i x hi)
    exact mem_of_superset h (union_subset_union_right K (subset_iUnion D i))
  let G : ClosedDiscFilling I S K :=
    { chart := Φ
      continuous := fun i => (hΦ i).continuous.continuousOn
      injective_disc := hInj
      core_closed := core.closed
      disjoint_discs := hDisc
      overlap := fun i => by
        have hi : Φ i '' closedBall (0 : ℂ) 1 = D i ∪ Φ i '' sphere (0 : ℂ) 1 := by
          change _ = Φ i '' ball (0 : ℂ) 1 ∪ _
          rw [← image_union, ball_union_sphere]
        have hs : Φ i '' sphere (0 : ℂ) 1 ⊆ K :=
          ((hBoundary i).trans (hFront i).symm).subset.trans (hCoreFront i)
        rw [hi, inter_union_distrib_left, (hOut i).symm.inter_eq, empty_union, inter_eq_right.2 hs]
      cover := by
        apply eq_univ_of_forall
        intro x
        exact union_subset_union_right K (iUnion_mono fun _ => image_mono ball_subset_closedBall)
          (hFull.symm ▸ mem_univ x) }
  obtain ⟨E, -⟩ := exists_homeomorph_of_closed_disc_fillings F G H
    (fun i x => (hMatch i x).trans (by rw [show G.boundary i = _ from hBoundary i]))
  have : CompactSpace S := hS.1
  refine ⟨E.symm.compactSpace, fun x => ?_⟩
  obtain ⟨G⟩ := hS.2 (E x)
  exact ⟨(FundamentalGroup.homeomorphMulEquiv E x).trans G⟩

end Thurston
