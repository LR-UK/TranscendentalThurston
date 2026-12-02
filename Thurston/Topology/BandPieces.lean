module

public import Thurston.Topology.RingRegion
public import LiZhongQC.Ch01.S05_ExtremalProblems

@[expose] public section

/-! # The complementary pieces of a ring region, and separation (band route A, P2)

For nested Jordan curves `C₂` inside `C₁`, the complement in `ℂ̂` of `Ω = ringRegion C₁ C₂` is
`P ∪ Q`, with `P = filledHull C₂` and `Q = closure (outside of C₁)` (`ringRegion_pieces`). These are
disjoint, closed and connected, so they are exactly the two components.

* `connectedComponentIn_eq_of_closed_cover`: in a union of two disjoint closed sets, the component
  of a point of the preconnected one is that set.
* `separatesComplement_ringRegion`: if `D₂ ⊆ … ⊆ D₁` lie between `C₂` and `C₁`, in the sense
  `filledHull C₂ ⊆ filledHull D₂` and `filledHull D₁ ⊆ filledHull C₁`, then the inner ring
  separates the two complementary components of the outer ring (Li–Zhong
  `mo_separatesComplement_of_pieces`). This is the separation hypothesis of the planar serial
  inequality `confMod_finset_sum_le`.
-/

open Set Metric Topology TauCeti

noncomputable section

namespace Thurston

/-- **Components in a union of two disjoint closed sets.** -/
theorem connectedComponentIn_eq_of_closed_cover {α : Type*} [TopologicalSpace α]
    {F K₁ K₂ : Set α} (hF : F = K₁ ∪ K₂) (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (hd : Disjoint K₁ K₂) (hp : IsPreconnected K₁) {x : α} (hx : x ∈ K₁) :
    connectedComponentIn F x = K₁ := by
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := F) (x := x)
    have hCF : connectedComponentIn F x ⊆ K₁ ∪ K₂ := hF ▸ connectedComponentIn_subset F x
    have hempty : connectedComponentIn F x ∩ (K₁ ∩ K₂) = ∅ := by
      rw [disjoint_iff_inter_eq_empty.1 hd, inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hC) K₁ K₂ h₁ h₂ hCF hempty with h | h
    · exact h
    · have hxF : x ∈ F := hF ▸ Or.inl hx
      exact absurd (h (mem_connectedComponentIn hxF)) (disjoint_left.1 hd hx)
  · exact hp.subset_connectedComponentIn hx (hF ▸ subset_union_left)

variable {C₁ C₂ : Set ℂ}

/-- **The complementary pieces of a ring region.** -/
theorem ringRegion_pieces (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) :
    (LiZhongQC.toExt (ringRegion C₁ C₂))ᶜ = LiZhongQC.toExt (filledHull C₂) ∪
        closure (LiZhongQC.toExt (filledHull C₁)ᶜ) ∧
      IsClosed (LiZhongQC.toExt (filledHull C₂)) ∧
      IsClosed (closure (LiZhongQC.toExt (filledHull C₁)ᶜ)) ∧
      IsPreconnected (LiZhongQC.toExt (filledHull C₂)) ∧
      IsPreconnected (closure (LiZhongQC.toExt (filledHull C₁)ᶜ)) ∧
      Disjoint (LiZhongQC.toExt (filledHull C₂)) (closure (LiZhongQC.toExt (filledHull C₁)ᶜ)) := by
  set Ω := ringRegion C₁ C₂ with hΩ
  set I := filledHull C₁ \ C₁ with hI
  have hfh := filledHull_subset_inside h₁ h₂ hin
  have hIo : IsOpen I := by rw [hI, ← h₁.interior_filledHull]; exact isOpen_interior
  set S₁ : Set (OnePoint ℂ) := LiZhongQC.toExt (filledHull C₂) with hS₁
  set S₂ : Set (OnePoint ℂ) := closure (LiZhongQC.toExt (filledHull C₁)ᶜ) with hS₂
  have hcoe : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.continuous_coe
  have hS₁c : IsClosed S₁ :=
    ((isCompact_filledHull_of_isJordanCurve h₂).image hcoe).isClosed
  have hS₁p : IsPreconnected S₁ := by
    have : IsPreconnected (filledHull C₂) := by
      rw [← h₂.closure_filledHull_sdiff]
      exact h₂.isConnected_filledHull_sdiff.isPreconnected.closure
    exact this.image _ hcoe.continuousOn
  have hS₂p : IsPreconnected S₂ :=
    ((isConnected_compl_filledHull rank_lt h₁.isCompact.isBounded).isPreconnected.image _
      hcoe.continuousOn).closure
  have hS₂I : S₂ ⊆ (LiZhongQC.toExt I)ᶜ := by
    refine closure_minimal ?_ (OnePoint.isOpen_image_coe.2 hIo).isClosed_compl
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [OnePoint.coe_eq_coe] at hwz
    exact hz (hwz ▸ hw.1)
  have hS₁I : S₁ ⊆ LiZhongQC.toExt I := image_mono hfh
  have hΩI : Ω ⊆ I := sdiff_subset
  have hcov : (LiZhongQC.toExt Ω)ᶜ = S₁ ∪ S₂ := by
    ext p
    constructor
    · intro hp
      induction p using OnePoint.rec with
      | infty => exact Or.inr (infty_mem_closure_toExt_compl h₁)
      | coe z =>
        by_cases hz2 : z ∈ filledHull C₂
        · exact Or.inl ⟨z, hz2, rfl⟩
        · right
          have hzI : z ∉ I := fun hzI => hp ⟨z, ⟨hzI, hz2⟩, rfl⟩
          have hzc : z ∈ closure (filledHull C₁)ᶜ := by
            rw [h₁.closure_compl_filledHull]; exact hzI
          exact image_closure_subset_closure_image hcoe ⟨z, hzc, rfl⟩
    · rintro (hp | hp) ⟨z, hz, rfl⟩
      · obtain ⟨w, hw, hwz⟩ := hp
        rw [OnePoint.coe_eq_coe] at hwz
        exact hz.2 (hwz ▸ hw)
      · exact hS₂I hp ⟨z, hΩI hz, rfl⟩
  exact ⟨hcov, hS₁c, isClosed_closure, hS₁p, hS₂p,
    disjoint_left.2 fun p hp1 hp2 => hS₂I hp2 (hS₁I hp1)⟩

/-- **Nested ring regions separate.** -/
theorem separatesComplement_ringRegion {D₁ D₂ : Set ℂ} (h₁ : IsJordanCurve C₁)
    (h₂ : IsJordanCurve C₂) (hin : C₂ ⊆ filledHull C₁ \ C₁) (k₁ : IsJordanCurve D₁)
    (k₂ : IsJordanCurve D₂) (kin : D₂ ⊆ filledHull D₁ \ D₁)
    (hP : filledHull C₂ ⊆ filledHull D₂) (hQ : filledHull D₁ ⊆ filledHull C₁) :
    LiZhongQC.SeparatesComplement (ringRegion D₁ D₂) (ringRegion C₁ C₂) := by
  obtain ⟨hcV, hPc, hQc, hPp, hQp, hPQ⟩ := ringRegion_pieces h₁ h₂ hin
  obtain ⟨hcU, hP'c, hQ'c, hP'p, hQ'p, hP'Q'⟩ := ringRegion_pieces k₁ k₂ kin
  refine LiZhongQC.mo_separatesComplement_of_pieces hcV
    (fun x hx => connectedComponentIn_eq_of_closed_cover hcV hPc hQc hPQ hPp hx)
    (fun x hx => connectedComponentIn_eq_of_closed_cover (hcV.trans (union_comm _ _)) hQc hPc
      hPQ.symm hQp hx)
    hcU (fun x hx => connectedComponentIn_eq_of_closed_cover hcU hP'c hQ'c hP'Q' hP'p hx)
    (fun x hx => connectedComponentIn_eq_of_closed_cover (hcU.trans (union_comm _ _)) hQ'c hP'c
      hP'Q'.symm hQ'p hx) hP'Q' (image_mono hP) ?_ ?_ ?_
  · exact closure_mono (image_mono (compl_subset_compl.2 hQ))
  · obtain ⟨c, hc⟩ := h₂.nonempty
    exact ⟨_, c, subset_filledHull hc, rfl⟩
  · exact ⟨_, infty_mem_closure_toExt_compl h₁⟩

end Thurston
