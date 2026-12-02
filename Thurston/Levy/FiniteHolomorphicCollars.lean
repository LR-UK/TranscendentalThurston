module

public import Thurston.Levy.HolomorphicCollarComplement

@[expose] public section

/-! # Disjoint collars of finitely many analytic boundary circles -/

open Set Metric Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Finitely many pairwise disjoint compact sets in a Hausdorff space
have pairwise disjoint open neighborhoods. -/
theorem exists_pairwise_disjoint_open_of_compact_family
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    (S : I → Set X) (hS : ∀ i, IsCompact (S i))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i) ∧ S i ⊆ W i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  classical
  have h (i j : I) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ S i ⊆ U ∧ S j ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h hij).elim⟩
    · obtain ⟨U, V, hU, hV, hSU, hSV, hdUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact_isClosed (hS i) (hS j) (hS j).isClosed (hd hij)
      exact ⟨U, V, hU, hV, hSU, hSV, fun _ => hdUV⟩
  choose U V hU hV hSU hSV hdUV using h
  let W (i : I) := (⋂ j, U i j) ∩ (⋂ j, V j i)
  refine ⟨W, fun i => ⟨(isOpen_iInter_of_finite (hU i)).inter
    (isOpen_iInter_of_finite fun j => hV j i), ?_⟩, ?_⟩
  · exact subset_inter (subset_iInter fun j => hSU i j) (subset_iInter fun j => hSV j i)
  · intro i j hij
    exact (hdUV i j hij).mono
      (inter_subset_left.trans (iInter_subset (U i) j))
      (inter_subset_right.trans (iInter_subset (fun k => V k j) i))

/-- Choose annular subcollars whose image closures can be kept in
pairwise disjoint open neighborhoods of the given boundary circles. -/
theorem CollaredBorderedCore.exists_disjoint_holomorphic_collars
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {A : Finset X} {K : Set X} (C : CollaredBorderedCore (I := I) A K)
    (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i)) :
    ∃ (W : I → Set X) (a b : I → ℝ),
      (Pairwise fun i j => Disjoint (W i) (W j)) ∧
      ∀ i, IsOpen (W i) ∧ 0 < a i ∧ a i < (P i).radius ∧ (P i).radius < b i ∧
        {z : ℂ | a i ≤ ‖z‖ ∧ ‖z‖ ≤ b i} ⊆ (P i).dom ∧
        MapsTo (fun z => ((P i).chart z : X)) {z : ℂ | a i ≤ ‖z‖ ∧ ‖z‖ ≤ b i} (W i) := by
  classical
  let R (i : I) : Set X := range fun t => (C.boundary i t : X)
  have hR (i : I) : IsCompact (R i) :=
    isCompact_range (continuous_subtype_val.comp (C.boundary i).continuous)
  obtain ⟨W, hW, hdW⟩ := exists_pairwise_disjoint_open_of_compact_family R hR
    C.disjoint_boundary
  have h (i : I) : ∃ a b : ℝ, 0 < a ∧ a < (P i).radius ∧ (P i).radius < b ∧
      {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ (P i).dom ∧
      MapsTo (fun z => ((P i).chart z : X)) {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} (W i) := by
    let D := (P i).dom ∩ (fun z => ((P i).chart z : X)) ⁻¹' W i
    have hCont : ContinuousOn (fun z => ((P i).chart z : X)) (P i).dom :=
      continuous_subtype_val.comp_continuousOn
        (fun z hz => ((P i).holomorphic z hz).continuousAt.continuousWithinAt)
    have hD : IsOpen D := hCont.isOpen_inter_preimage (P i).open_dom (hW i).1
    have hSD : sphere (0 : ℂ) (P i).radius ⊆ D := by
      rw [← range_complex_mul_circle (P i).radius_pos]
      rintro _ ⟨t, rfl⟩
      exact ⟨(P i).circle_mem t, (hW i).2 ⟨t, congrArg Subtype.val ((P i).boundary t)⟩⟩
    obtain ⟨a', b', ha', har, hrb, hD'⟩ :=
      exists_round_annulus_subset_open_of_sphere_subset hD (P i).radius_pos hSD
    obtain ⟨a, h'a, ha⟩ := exists_between har
    obtain ⟨b, hb, hb'⟩ := exists_between hrb
    have hs : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ D :=
      fun _ hz => hD' ⟨h'a.trans_le hz.1, hz.2.trans_lt hb'⟩
    exact ⟨a, b, ha'.trans h'a, ha, hb, fun z hz => (hs hz).1, fun z hz => (hs hz).2⟩
  choose a b ha haR hRb hDom hMaps using h
  exact ⟨W, a, b, hdW, fun i => ⟨(hW i).1, ha i, haR i, hRb i, hDom i, hMaps i⟩⟩

end Thurston
