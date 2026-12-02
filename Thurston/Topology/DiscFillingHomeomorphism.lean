module

public import Thurston.Topology.DiscBoundaryExtension
public import Thurston.Topology.GlueClosedPieces

@[expose] public section

/-! # Capping a bordered core is topologically determined by its boundary identification -/

open Set Function Metric Topology

noncomputable section

namespace Thurston

/-- A closed core and its pairwise disjoint closed filling discs.
Each disc intersects the core exactly in its boundary circle. -/
structure ClosedDiscFilling (I X : Type*) [TopologicalSpace X] (K : Set X) where
  chart : I → ℂ → X
  continuous i : ContinuousOn (chart i) (closedBall 0 1)
  injective_disc i : InjOn (chart i) (closedBall 0 1)
  core_closed : IsClosed K
  disjoint_discs : Pairwise fun i j => Disjoint (chart i '' closedBall 0 1) (chart j '' closedBall 0 1)
  overlap i : K ∩ (chart i '' closedBall 0 1) = chart i '' sphere 0 1
  cover : K ∪ ⋃ i, chart i '' closedBall 0 1 = univ

namespace ClosedDiscFilling

variable {I X : Type*} [TopologicalSpace X] {K : Set X}
  (D : ClosedDiscFilling I X K)

/-- The closed disc attached to the indicated boundary component. -/
def disc (i : I) : Set X := D.chart i '' closedBall 0 1

/-- The circle along which the indicated disc is attached. -/
def boundary (i : I) : Set X := D.chart i '' sphere 0 1

theorem boundary_subset_core (i : I) : D.boundary i ⊆ K :=
  (D.overlap i).superset.trans inter_subset_left

private def pieces : Option I → Set X
  | none => K
  | some i => D.disc i

private theorem union_pieces : (⋃ i, D.pieces i) = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ K ∪ ⋃ i, D.disc i := D.cover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · exact mem_iUnion.2 ⟨none, hx⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨some i, hi⟩

private theorem closed_pieces [T2Space X] (i : Option I) : IsClosed (D.pieces i) := by
  cases i with
  | none => exact D.core_closed
  | some i => exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (D.continuous i)).isClosed

end ClosedDiscFilling

/-- A homeomorphism of two bordered cores matching the indexed
boundary circles extends over both closed disc fillings. -/
theorem exists_homeomorph_of_closed_disc_fillings
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {K : Set X} {L : Set Y} (A : ClosedDiscFilling I X K) (B : ClosedDiscFilling I Y L)
    (e : K ≃ₜ L)
    (h : ∀ i (x : K), (x : X) ∈ A.boundary i ↔ (e x : Y) ∈ B.boundary i) :
    ∃ E : X ≃ₜ Y, ∀ x : K, E x = (e x : Y) := by
  classical
  let C (i : I) : A.boundary i ≃ₜ B.boundary i :=
    { toFun := fun x => ⟨e ⟨x, A.boundary_subset_core i x.2⟩, (h i _).1 x.2⟩
      invFun := fun y => ⟨e.symm ⟨y, B.boundary_subset_core i y.2⟩,
        (h i _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (congrArg (fun z : K => (z : X)) (e.symm_apply_apply ⟨x, A.boundary_subset_core i x.2⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun z : L => (z : Y)) (e.apply_symm_apply ⟨y, B.boundary_subset_core i y.2⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  choose F hF using fun i =>
    exists_disc_homeomorph_extending_boundary (A.continuous i) (B.continuous i)
      (A.injective_disc i) (B.injective_disc i) (C i)
  let G (i : Option I) : A.pieces i ≃ₜ B.pieces i :=
    match i with
    | none => e
    | some j => F j
  have hG' (i : I) (x : X) (hx : x ∈ K) (hxi : x ∈ A.disc i) :
      (G none ⟨x, hx⟩ : Y) = (G (some i) ⟨x, hxi⟩ : Y) := by
    have hxB : x ∈ A.boundary i := (A.overlap i).le ⟨hx, hxi⟩
    exact (hF i ⟨x, hxB⟩).symm
  have hGinv (i : I) (y : Y) (hy : y ∈ L) (hyi : y ∈ B.disc i) :
      ((G none).symm ⟨y, hy⟩ : X) = ((G (some i)).symm ⟨y, hyi⟩ : X) := by
    let x := e.symm ⟨y, hy⟩
    have hyB : y ∈ B.boundary i := (B.overlap i).le ⟨hy, hyi⟩
    have hxB : (x : X) ∈ A.boundary i :=
      (h i x).2 (by change (e (e.symm ⟨y, hy⟩) : Y) ∈ B.boundary i; rw [e.apply_symm_apply]; exact hyB)
    have hxi : (x : X) ∈ A.disc i := (image_mono sphere_subset_closedBall) hxB
    have heq : F i ⟨x, hxi⟩ = (⟨y, hyi⟩ : B.disc i) := Subtype.ext (by
      have hc := (hG' i x x.2 hxi).symm
      change (F i ⟨x, hxi⟩ : Y) = (e (e.symm ⟨y, hy⟩) : Y) at hc
      simpa only [e.apply_symm_apply] using hc)
    have hh := ((F i).symm_apply_apply ⟨x, hxi⟩).symm.trans (congrArg (F i).symm heq)
    exact congrArg (fun w : A.chart i '' closedBall (0 : ℂ) 1 => (w : X)) hh
  have hAgree (i j : Option I) (x : X) (hi : x ∈ A.pieces i) (hj : x ∈ A.pieces j) :
      (G i ⟨x, hi⟩ : Y) = (G j ⟨x, hj⟩ : Y) := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact hG' j x hi hj
    | some i =>
      cases j with
      | none => exact (hG' i x hj hi).symm
      | some j =>
        by_cases hij : i = j
        · subst j
          rfl
        · exact (Set.disjoint_left.1 (A.disjoint_discs hij) hi hj).elim
  have hAgreeInv (i j : Option I) (y : Y) (hi : y ∈ B.pieces i) (hj : y ∈ B.pieces j) :
      ((G i).symm ⟨y, hi⟩ : X) = ((G j).symm ⟨y, hj⟩ : X) := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact hGinv j y hi hj
    | some i =>
      cases j with
      | none => exact (hGinv i y hj hi).symm
      | some j =>
        by_cases hij : i = j
        · subst j
          rfl
        · exact (Set.disjoint_left.1 (B.disjoint_discs hij) hi hj).elim
  obtain ⟨E, hE, -⟩ := exists_homeomorph_of_finite_closed_pieces A.pieces B.pieces
    A.closed_pieces B.closed_pieces A.union_pieces B.union_pieces G hAgree hAgreeInv
  exact ⟨E, hE none⟩

end Thurston
