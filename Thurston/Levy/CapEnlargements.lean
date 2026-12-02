module

public import Thurston.Topology.DiscExtension
public import Thurston.Levy.EnlargedCapOverlaps

@[expose] public section

/-! # Enlargement of the complementary caps of a bordered surface -/

open Set Metric

namespace Thurston

/-- The disc charts extend beyond their boundary circles. A finite
family can be enlarged while avoiding the other closed caps and all
marks outside the respective cap. -/
theorem exists_avoiding_cap_enlargements
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    {P : Set X} (hP : P.Finite) (Φ : I → ℂ → X)
    (hΦ : ∀ i, IsLocalHomeomorph (Φ i))
    (hinj : ∀ i, InjOn (Φ i) (closedBall 0 1))
    (hdisj : Pairwise fun i j =>
      Disjoint (Φ i '' closedBall (0 : ℂ) 1) (Φ j '' closedBall (0 : ℂ) 1)) :
    ∃ r : I → ℝ, ∀ i, 1 < r i ∧ InjOn (Φ i) (closedBall 0 (r i)) ∧
      (∀ j, j ≠ i → Disjoint (Φ i '' ball (0 : ℂ) (r i)) (Φ j '' closedBall (0 : ℂ) 1)) ∧
      (Φ i '' ball (0 : ℂ) (r i)) ∩ P ⊆ Φ i '' closedBall 0 1 := by
  classical
  let C (j : I) := Φ j '' closedBall (0 : ℂ) 1
  have hC (j : I) : IsClosed (C j) :=
    ((isCompact_closedBall (0 : ℂ) 1).image (hΦ j).continuous).isClosed
  have hOne (i : I) : ∃ r : ℝ, 1 < r ∧ InjOn (Φ i) (closedBall 0 r) ∧
      (∀ j, j ≠ i → Disjoint (Φ i '' ball (0 : ℂ) r) (C j)) ∧
      (Φ i '' ball (0 : ℂ) r) ∩ P ⊆ C i := by
    let B := (⋃ j : {j : I // j ≠ i}, C j) ∪ (P \ C i)
    have hB : IsClosed B :=
      (isClosed_iUnion_of_finite fun j : {j : I // j ≠ i} => hC j).union
        ((hP.sdiff : (P \ C i).Finite).isClosed)
    have hCB : Disjoint (C i) B := by
      apply Set.disjoint_union_right.2
      refine ⟨Set.disjoint_iUnion_right.2 (fun j => hdisj (Ne.symm j.2)), ?_⟩
      exact Set.disjoint_left.2 fun _ hx hy => hy.2 hx
    have h1 : closedBall (0 : ℂ) 1 ⊆ Φ i ⁻¹' Bᶜ := fun z hz h =>
      Set.disjoint_left.1 hCB (mem_image_of_mem _ hz) h
    obtain ⟨a, ha, hainj⟩ := exists_larger_closedDisc_injOn_of_isLocalHomeomorph (hΦ i) (hinj i)
    obtain ⟨b, hb, hbB⟩ := exists_larger_closedDisc_subset_of_isOpen
      (hB.isOpen_compl.preimage (hΦ i).continuous) h1
    have hban : Φ i '' ball (0 : ℂ) (min a b) ⊆ Bᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hbB (closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall hw))
    refine ⟨min a b, lt_min ha hb, hainj.mono (closedBall_subset_closedBall (min_le_left _ _)), ?_, ?_⟩
    · intro j hj
      exact Set.disjoint_left.2 fun x hx hy => hban hx (Or.inl (mem_iUnion.2 ⟨⟨j, hj⟩, hy⟩))
    · intro x hx
      by_contra h
      exact hban hx.1 (Or.inr ⟨hx.2, h⟩)
  choose r hr using hOne
  exact ⟨r, hr⟩

end Thurston
