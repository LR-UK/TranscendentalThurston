module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Levy.RationalWholeCoreBoundary

@[expose] public section

/-! # Full boundary coverage in the rational regular locus -/

open Set Function Metric Topology LiZhongQC

noncomputable section
namespace Thurston

/-- For a placed upper core over an all-inessential lower core, the
indexed upper boundary circles over each lower cap exhaust its
regular inverse image. The cover map is initially specified on the
open interiors, as in the placed limiting covers. -/
theorem rational_regular_cap_preimages_of_inessential_core_boundary
    {S I Y : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [PreconnectedSpace S]
    [Finite I] [TopologicalSpace Y] {A : Finset S} {K K' : Set S}
    (core : CollaredBorderedCore (I := I) A K)
    (hNoSmallDisc : ∀ e : ℂ → S, IsLocalHomeomorph e → InjOn e (closedBall 0 1) →
      ∀ marks : Finset S, marks.card ≤ 1 → e '' closedBall 0 1 ∩ (A : Set S) ⊆ (marks : Set S) →
      ¬ K ⊆ e '' closedBall 0 1)
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set S) \ {a})ᶜ) : Set S),
      IsCoveringMap p ∧ Surjective p)
    (hBad : ∀ i, ¬ IsEssentialLoop (core.boundary i) ∨ IsPeripheralLoop A (core.boundary i))
    (F : S → S) (hF : Continuous F)
    (hCover : IsCoveringMapOn F ((A : Set S)ᶜ))
    [PathConnectedSpace (F ⁻¹' ((A : Set S)ᶜ))]
    (hK' : IsClosed K') (hK'dense : K' ⊆ closure (interior K'))
    {p : Y → ↥((Subtype.val : puncturedOpens A → S) ⁻¹' interior K)}
    (hp : IsCoveringMap p) (g : C(Y, ↥(F ⁻¹' ((A : Set S)ᶜ))))
    (hg : ((A : Set S)ᶜ).restrictPreimage F ∘ g = Subtype.val ∘ p)
    (hgRange : range g = (Subtype.val : ↥(F ⁻¹' ((A : Set S)ᶜ)) → S) ⁻¹' interior K')
    (y : ↥((Subtype.val : puncturedOpens A → S) ⁻¹' interior K)) (u : p ⁻¹' {y})
    {J : I → Type*}
    (upper : (i : I) → J i → ClosedCircleLift (((A : Set S)ᶜ).restrictPreimage F) (core.boundary i))
    (hUpper : ∀ x : ↥(F ⁻¹' ((A : Set S)ᶜ)), (x : S) ∈ frontier K' →
      x ∈ ⋃ i, ⋃ j, range (upper i j).loop) (i : I) :
    (((A : Set S)ᶜ).restrictPreimage F) ⁻¹' range (core.boundary i) ⊆ ⋃ j, range (upper i j).loop := by
  let V := (A : Set S)ᶜ
  let E := F ⁻¹' V
  let Q : E → V := V.restrictPreimage F
  let W : Set V := Subtype.val ⁻¹' K
  let W' : Set E := Subtype.val ⁻¹' K'
  have hV : IsOpen V := A.finite_toSet.isClosed.isOpen_compl
  have hE : IsOpen E := hV.preimage hF
  have hWInterior : interior W = Subtype.val ⁻¹' interior K :=
    (hV.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage continuous_subtype_val K).symm
  have hW'Interior : interior W' = Subtype.val ⁻¹' interior K' :=
    (hE.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage continuous_subtype_val K').symm
  have hWClosure : closure (interior W) = W := by
    rw [hWInterior, ← hV.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, subset_antisymm (closure_minimal interior_subset core.closed) core.closure_interior]
  have hW'Closure : closure (interior W') = W' := by
    rw [hW'Interior, ← hE.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, subset_antisymm (closure_minimal interior_subset hK') hK'dense]
  have hπ' := surjective_fundamentalGroup_of_inessential_core_boundary core (P := (A : Set S))
    Subset.rfl hNoSmallDisc hπ hπS hremove hBad y
  have hInt : IsPathConnected ((Subtype.val : V → S) ⁻¹' interior K) := by
    have hSub : interior K ⊆ V := interior_subset.trans core.avoids_marks
    exact (hV.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isPathConnected_iff).2 (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hSub]
      exact core.pathConnected)
  let e : ↥((Subtype.val : V → S) ⁻¹' interior K) ≃ₜ (interior W : Set V) :=
    Homeomorph.setCongr hWInterior.symm
  let _ : PathConnectedSpace ↥((Subtype.val : V → S) ⁻¹' interior K) :=
    isPathConnected_iff_pathConnectedSpace.1 hInt
  let _ : PathConnectedSpace (interior W : Set V) := e.pathConnectedSpace
  let p' : Y → (interior W : Set V) := e ∘ p
  have hp' : IsCoveringMap p' := hp.homeomorph_comp e
  have hg' : Q ∘ g = Subtype.val ∘ p' := hg
  have hπ'' : Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal (interior W)) (e y)) := by
    let j₁ : C(↥((Subtype.val : V → S) ⁻¹' interior K), V) := ContinuousMap.subtypeVal _
    let j₂ : C(↥(interior W), V) := ContinuousMap.subtypeVal _
    let eC : C(↥((Subtype.val : V → S) ⁻¹' interior K), ↥(interior W)) := ⟨e, e.continuous⟩
    have he : j₂.comp eC = j₁ := by ext x; rfl
    let y₁ : ↥((Subtype.val : V → S) ⁻¹' interior K) := y
    have hs : Surjective (FundamentalGroup.map (j₂.comp eC) y₁) := he.symm ▸ hπ'
    rw [FundamentalGroup.map_comp] at hs
    exact Surjective.of_comp hs
  let u' : p' ⁻¹' {e y} := ⟨u, congrArg e u.2⟩
  have hFront := frontier_eq_preimage_of_whole_core hp' hCover.isCoveringMap_restrictPreimage
    g hg' hWClosure hW'Closure (hgRange.trans hW'Interior.symm) u' hπ''
  have hWFront : frontier W = Subtype.val ⁻¹' frontier K :=
    (hV.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val K).symm
  have hW'Front : frontier W' = Subtype.val ⁻¹' frontier K' :=
    (hE.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val K').symm
  let β (j : I) : C(Circle, V) := core.boundary j
  refine cap_preimage_subset_placed_upper_boundaries β upper hFront ?_ ?_ ?_ i
  · intro j
    rintro _ ⟨t, rfl⟩
    rw [hWFront]
    change (core.boundary j t : S) ∈ frontier K
    rw [core.frontier_eq]
    exact mem_iUnion.2 ⟨j, mem_range_self t⟩
  · intro j k hne
    apply Set.disjoint_left.2
    rintro x ⟨t, ht⟩ ⟨s, hs⟩
    exact Set.disjoint_left.1 (core.disjoint_boundary hne)
      (show (x : S) ∈ range (fun u => (core.boundary j u : S)) from ⟨t, congrArg Subtype.val ht⟩)
      (show (x : S) ∈ range (fun u => (core.boundary k u : S)) from ⟨s, congrArg Subtype.val hs⟩)
  · intro x hx
    have hex : x ∈ (Subtype.val : E → S) ⁻¹' frontier K' := hW'Front ▸ hx
    exact hUpper x hex

end Thurston
