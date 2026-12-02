module

public import Thurston.Topology.PeripheralDisc
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! # Closed discs on the two sides of a simple marked loop -/

open Set Metric Topology LiZhongQC
open scoped Classical

namespace Thurston

theorem image_ball_eq_image_closedBall_sdiff_image_sphere
    {S : Type*} {F : ℂ → S} (hI : InjOn F (closedBall 0 1)) :
    F '' ball 0 1 = F '' closedBall 0 1 \ F '' sphere 0 1 := by
  refine subset_antisymm ?_ ?_
  · rintro y ⟨u, hu, rfl⟩
    refine ⟨mem_image_of_mem _ (ball_subset_closedBall hu), ?_⟩
    rintro ⟨v, hv, he⟩
    have hev := hI (sphere_subset_closedBall hv) (ball_subset_closedBall hu) he
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hv).ge)
      (mem_ball_zero_iff.1 (hev.symm ▸ hu))
  · rintro y ⟨⟨u, hu, rfl⟩, hnot⟩
    have hun : ‖u‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hu) (fun he =>
      hnot (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 he)))
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hun)

/-- The open interior of an embedded closed disc is one component
of the complement of its boundary. -/
theorem connectedComponentIn_compl_disc_boundary
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {F : ℂ → S} (hF : Continuous F) (hI : InjOn F (closedBall 0 1))
    (hopen : IsOpen (F '' ball 0 1)) {x : S} (hx : x ∈ F '' ball 0 1) :
    connectedComponentIn (F '' sphere 0 1)ᶜ x = F '' ball 0 1 := by
  let U := (F '' sphere 0 1)ᶜ
  have hsplit : F '' closedBall 0 1 = F '' ball 0 1 ∪ F '' sphere 0 1 := by
    rw [← ball_union_sphere, image_union]
  have hsub : F '' ball 0 1 ⊆ U := by
    rw [image_ball_eq_image_closedBall_sdiff_image_sphere hI]
    exact fun _ hx => hx.2
  have hpre : IsPreconnected (F '' ball 0 1) :=
    (convex_ball _ _).isPreconnected.image F hF.continuousOn
  refine subset_antisymm ?_ (hpre.subset_connectedComponentIn hx hsub)
  have hU (z : U) : (z : S) ∈ F '' ball 0 1 ↔ (z : S) ∈ F '' closedBall 0 1 := by
    rw [hsplit]
    exact or_iff_left z.2 |>.symm
  have hclopen : IsClopen ((↑) ⁻¹' (F '' ball 0 1) : Set U) := by
    refine ⟨?_, hopen.preimage continuous_subtype_val⟩
    rw [show ((↑) ⁻¹' (F '' ball 0 1) : Set U) = (↑) ⁻¹' (F '' closedBall 0 1)
      from Set.ext hU]
    exact ((isCompact_closedBall _ _).image hF).isClosed.preimage continuous_subtype_val
  rw [connectedComponentIn_eq_image (hsub hx)]
  rintro y ⟨z, hz, rfl⟩
  exact hclopen.connectedComponent_subset hx hz

/-- If two embedded discs cover the complement of a common boundary,
any other embedded disc with that boundary has the same image as one of them. -/
theorem image_closedDisc_eq_of_two_sides
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {F G D : ℂ → S} (hF : Continuous F) (hG : Continuous G) (hD : Continuous D)
    (hiF : InjOn F (closedBall 0 1)) (hiG : InjOn G (closedBall 0 1))
    (hiD : InjOn D (closedBall 0 1))
    (hoF : IsOpen (F '' ball 0 1)) (hoG : IsOpen (G '' ball 0 1)) (hoD : IsOpen (D '' ball 0 1))
    (hbG : G '' sphere 0 1 = F '' sphere 0 1) (hbD : D '' sphere 0 1 = F '' sphere 0 1)
    (hcover : (F '' sphere 0 1)ᶜ ⊆ F '' ball 0 1 ∪ G '' ball 0 1) :
    D '' closedBall 0 1 = F '' closedBall 0 1 ∨
    D '' closedBall 0 1 = G '' closedBall 0 1 := by
  have hx : D 0 ∈ D '' ball 0 1 := mem_image_of_mem _ (mem_ball_self zero_lt_one)
  have hDx := connectedComponentIn_compl_disc_boundary hD hiD hoD hx
  rw [hbD] at hDx
  have hxc : D 0 ∈ (F '' sphere 0 1)ᶜ := by
    rw [image_ball_eq_image_closedBall_sdiff_image_sphere hiD, hbD] at hx
    exact hx.2
  rcases hcover hxc with hxF | hxG
  · have he := hDx.symm.trans (connectedComponentIn_compl_disc_boundary hF hiF hoF hxF)
    exact Or.inl (by simp only [← ball_union_sphere, image_union, he, hbD])
  · have hGx := connectedComponentIn_compl_disc_boundary hG hiG hoG hxG
    rw [hbG] at hGx
    exact Or.inr (by simp only [← ball_union_sphere, image_union, hDx.symm.trans hGx, hbD, hbG])

/-- If the two sides are discs and each has two distinct marks,
the common boundary is essential and nonperipheral. -/
theorem essential_nonperipheral_of_two_marked_disc_sides
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {A : Finset S} (γ : C(Circle, puncturedOpens A)) (hs : IsSimpleLoop γ)
    {F G : ℂ → S} (hF : Continuous F) (hG : Continuous G)
    (hiF : InjOn F (closedBall 0 1)) (hiG : InjOn G (closedBall 0 1))
    (hoF : IsOpen (F '' ball 0 1)) (hoG : IsOpen (G '' ball 0 1))
    (hbF : F '' sphere 0 1 = range (fun t => (γ t : S)))
    (hbG : G '' sphere 0 1 = range (fun t => (γ t : S)))
    (hcover : (F '' sphere 0 1)ᶜ ⊆ F '' ball 0 1 ∪ G '' ball 0 1)
    (hmarksF : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∈ F '' closedBall 0 1 ∧ b ∈ F '' closedBall 0 1)
    (hmarksG : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∈ G '' closedBall 0 1 ∧ b ∈ G '' closedBall 0 1)
    {pCover : ℂ → S} (hpCover : MS.IsHoloDiscCover (A : Set S) pCover)
    (hforget : ∀ a ∈ A, ∃ p : ℂ → S, MS.IsHoloDiscCover ((A : Set S) \ {a}) p) :
    IsEssentialLoop γ ∧ ¬ IsPeripheralLoop A γ := by
  have hmarks (D : ℂ → S) (hD : Continuous D) (hiD : InjOn D (closedBall 0 1))
      (hoD : IsOpen (D '' ball 0 1)) (hbD : D '' sphere 0 1 = range (fun t => (γ t : S))) :
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∈ D '' closedBall 0 1 ∧ b ∈ D '' closedBall 0 1 := by
    rcases image_closedDisc_eq_of_two_sides hF hG hD hiF hiG hiD hoF hoG hoD
        (hbG.trans hbF.symm) (hbD.trans hbF.symm) hcover with he | he
    · rwa [he]
    · rwa [he]
  have hess : IsEssentialLoop γ := by
    by_contra h
    obtain ⟨D, hD, hiD, hbD, hmD, hoD, -⟩ := exists_disc_of_not_essential hpCover γ hs h
    obtain ⟨a, ha, _, _, _, hDa, _⟩ := hmarks D hD hiD hoD hbD
    obtain ⟨z, hz, rfl⟩ := hDa
    exact hmD hz ha
  refine ⟨hess, ?_⟩
  rintro ⟨a, ha, hper⟩
  obtain ⟨p, hp⟩ := hforget a ha
  have hclosed : IsClosed ((A : Set S) \ {a}) := A.finite_toSet.sdiff.isClosed
  obtain ⟨D, hD, hiD, hbD, hsingle, -, hoD, -⟩ :=
    exists_disc_of_peripheral ha hclosed hp γ hs hess hper
  obtain ⟨b, hb, c, hc, hbc, hDb, hDc⟩ := hmarks D hD hiD hoD hbD
  obtain ⟨z, hz, rfl⟩ := hDb
  obtain ⟨w, hw, rfl⟩ := hDc
  exact hbc ((hsingle z hz hb).trans (hsingle w hw hc).symm)

end Thurston

