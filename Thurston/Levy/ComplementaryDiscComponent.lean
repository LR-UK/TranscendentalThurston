module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Levy.CapComplementTopology

@[expose] public section

/-! # Identifying the complementary component that is a disc -/

open Set Metric Filter Topology LiZhongQC

noncomputable section

namespace Thurston

/-- An embedding of the closed disc gives the closure and the frontier of
its open image. Continuity only on the closed disc is needed. -/
theorem closure_frontier_embedded_disc_of_continuousOn
    {X : Type*} [TopologicalSpace X] [T2Space X] {d : ℂ → X}
    (h : ContinuousOn d (closedBall (0 : ℂ) 1)) (hi : InjOn d (closedBall (0 : ℂ) 1))
    (ho : IsOpen (d '' ball (0 : ℂ) 1)) :
    closure (d '' ball (0 : ℂ) 1) = d '' closedBall 0 1 ∧
      frontier (d '' ball (0 : ℂ) 1) = d '' sphere 0 1 := by
  have hc : closure (d '' ball (0 : ℂ) 1) = d '' closedBall 0 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn h).isClosed
    · rintro _ ⟨z, hz, rfl⟩
      exact ((h z hz).mono ball_subset_closedBall).mem_closure_image
        (by rwa [closure_ball _ one_ne_zero])
  refine ⟨hc, ?_⟩
  rw [frontier, ho.interior_eq, hc, ← hi.image_sdiff_subset ball_subset_closedBall]
  exact congrArg (d '' ·) (closedBall_sdiff_ball)

/-- The given disc is the whole complementary component, and the analytic
circle on its frontier is its only boundary circle. -/
theorem CollaredBorderedCore.disc_eq_connectedComponentIn
    {I X : Type*} [TopologicalSpace X] [T2Space X] {A : Finset X} {K : Set X}
    (C : CollaredBorderedCore (I := I) A K) (i : I) (d : ℂ → X)
    (hc : ContinuousOn d (closedBall (0 : ℂ) 1)) (hi : InjOn d (closedBall (0 : ℂ) 1))
    (ho : IsOpen (d '' ball (0 : ℂ) 1)) (hd : Disjoint (d '' ball (0 : ℂ) 1) K)
    (hs : d '' sphere (0 : ℂ) 1 = range (fun z => (C.boundary i z : X))) :
    d '' ball (0 : ℂ) 1 = connectedComponentIn Kᶜ (d 0) ∧
      ∀ j, range (fun z => (C.boundary j z : X)) ⊆
        frontier (connectedComponentIn Kᶜ (d 0)) ↔ j = i := by
  let S := d '' ball (0 : ℂ) 1
  let B := connectedComponentIn Kᶜ (d 0)
  obtain ⟨-, hF⟩ := closure_frontier_embedded_disc_of_continuousOn hc hi ho
  rw [hs] at hF
  have hFK : frontier S ⊆ K := by
    rw [show frontier S = range (fun z => (C.boundary i z : X)) from hF]
    have hsub : range (fun z => (C.boundary i z : X)) ⊆ frontier K := by
      rw [C.frontier_eq]
      exact subset_iUnion (fun j : I => range (fun z => (C.boundary j z : X))) i
    exact hsub.trans (frontier_subset_closure.trans C.closed.closure_eq.subset)
  have hS : S ⊆ Kᶜ := fun _ hx hxK => Set.disjoint_left.1 hd hx hxK
  have hS₀ : d 0 ∈ S := mem_image_of_mem _ (mem_ball_self one_pos)
  have hSB : S ⊆ B :=
    ((convex_ball _ _).isPreconnected.image _
      (hc.mono ball_subset_closedBall)).subset_connectedComponentIn hS₀ hS
  have hBS : B ⊆ S := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨d 0, mem_connectedComponentIn (hS hS₀), hS₀⟩ ?_
    rintro x ⟨hx, hxB⟩
    by_contra hxS
    exact connectedComponentIn_subset Kᶜ (d 0) hxB (hFK
      (show x ∈ frontier S from ⟨hx, fun hz => hxS (interior_subset hz)⟩))
  have hEq : S = B := Subset.antisymm hSB hBS
  refine ⟨hEq, fun j => ?_⟩
  change range (fun z => (C.boundary j z : X)) ⊆ frontier B ↔ j = i
  rw [← hEq, hF]
  refine ⟨fun hj => ?_, fun he => he ▸ Subset.rfl⟩
  by_contra he
  let z : Circle := 1
  exact Set.disjoint_left.1 (C.disjoint_boundary he) (mem_range_self z) (hj (mem_range_self z))

end Thurston
