module

public import Thurston.Levy.PlanarCoreDiscs

@[expose] public section

/-! # Filling the inner complementary discs of a planar core -/

open Set Function Metric Topology Filter TauCeti

namespace Thurston

/-- The bounded open side of a Jordan curve is unchanged by filling. -/
theorem filledHull_jordan_inside {C : Set ℂ} (hC : IsJordanCurve C) :
    filledHull (filledHull C \ C) = filledHull C \ C := by
  obtain ⟨e, -, he, -⟩ := hC.exists_homeomorph_image_sphere
  rw [← he, ← image_filledHull e (ball (0 : ℂ) 1), filledHull_complex_ball 0 one_pos]

/-- The closed inner complementary discs fill a planar core up to
its outer Jordan disc. They stay strictly inside that outer disc. -/
theorem union_inner_caps_eq_outer_disc
    {I : Type*} [Finite I] {K : Set ℂ} (C : I → Set ℂ) (i : I)
    (hK : IsClosed K) (hne : (interior K).Nonempty)
    (hJ : ∀ j, IsJordanCurve (C j))
    (hFront : frontier K = ⋃ j, C j)
    (hsep : Pairwise fun j k => Disjoint (C j) (C k))
    (hside : ∀ j x, x ∈ C j → ∃ W ∈ 𝓝 x, IsPreconnected (W \ K))
    (hOuter : K ⊆ filledHull (C i))
    (hOut : ∀ j, j ≠ i → Disjoint (filledHull (C j) \ C j) K) :
    (∀ j, j ≠ i → filledHull (C j) ⊆ filledHull (C i) \ C i) ∧
      K ∪ (⋃ j : {j : I // j ≠ i}, filledHull (C j)) = filledHull (C i) := by
  let D (j : I) := filledHull (C j) \ C j
  let J := {j : I // j ≠ i}
  let R := D i
  let L := K ∪ ⋃ j : J, D j
  have hC (j : I) : C j ⊆ frontier K := by rw [hFront]; exact subset_iUnion C j
  have hCK (j : I) : C j ⊆ K := (hC j).trans hK.frontier_subset
  have hF (j : I) : frontier (D j) = C j := (hJ j).frontier_filledHull_sdiff
  have hCl (j : I) : closure (D j) = filledHull (C j) := (hJ j).closure_filledHull_sdiff
  have hDO (j : I) : IsOpen (D j) := by
    rw [show D j = filledHull (C j) \ C j from rfl, ← (hJ j).interior_filledHull]
    exact isOpen_interior
  have hIn (j : I) (hj : j ≠ i) : filledHull (C j) ⊆ R := by
    calc
      _ ⊆ filledHull R := filledHull_mono fun x hx =>
        ⟨hOuter (hCK j hx), fun hi => Set.disjoint_left.1 (hsep hj) hx hi⟩
      _ = R := filledHull_jordan_inside (hJ i)
  refine ⟨hIn, ?_⟩
  have hLC : L = K ∪ ⋃ j : J, closure (D j) := by
    apply subset_antisymm
    · rintro x (hx | hx)
      · exact Or.inl hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨j, subset_closure hj⟩)
    · rintro x (hx | hx)
      · exact Or.inl hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        rcases (closure_eq_self_union_frontier (D j) ▸ hj) with hd | hb
        · exact Or.inr (mem_iUnion.2 ⟨j, hd⟩)
        · exact Or.inl (hCK j (hF j ▸ hb))
  have hLclosed : IsClosed L := hLC.symm ▸ hK.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hLR : IsOpen (L ∩ R) := isOpen_iff_mem_nhds.2 fun x hx => by
    apply Filter.inter_mem _ ((hDO i).mem_nhds hx.2)
    rcases hx.1 with hxK | hxD
    · by_cases hInt : x ∈ interior K
      · exact mem_of_superset (isOpen_interior.mem_nhds hInt) (interior_subset.trans subset_union_left)
      · have hF' : x ∈ frontier K := ⟨hK.closure_eq.symm ▸ hxK, hInt⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hFront ▸ hF')
        have hji : j ≠ i := fun h => hx.2.2 (h ▸ hj)
        have hd := union_outward_cap_mem_nhds_of_preconnected_exterior (hDO j) (hOut j hji)
          ((hF j).trans_subset (hCK j)) ((hF j).symm ▸ hj) (hside j x hj)
        exact mem_of_superset hd (union_subset_union_right K (subset_iUnion (fun j : J => D j) ⟨j, hji⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hxD
      exact mem_of_superset ((hDO j).mem_nhds hj) ((subset_iUnion (fun j : J => D j) j).trans subset_union_right)
  let T : Set R := Subtype.val ⁻¹' L
  have hTeq : T = (Subtype.val : R → ℂ) ⁻¹' (L ∩ R) := by
    ext x
    exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩
  have hTcl : IsClopen T :=
    ⟨hLclosed.preimage continuous_subtype_val, hTeq.symm ▸ hLR.preimage continuous_subtype_val⟩
  have hKR : interior K ⊆ R := by
    rw [show R = filledHull (C i) \ C i from rfl, ← (hJ i).interior_filledHull]
    exact interior_mono hOuter
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hKR hx⟩, Or.inl (interior_subset hx)⟩
  letI : PreconnectedSpace R :=
    isPreconnected_iff_preconnectedSpace.1 (hJ i).isConnected_filledHull_sdiff.isPreconnected
  have hRT : T = univ := hTcl.eq_univ hTne
  have hRsub : R ⊆ L := fun x hx =>
    show (⟨x, hx⟩ : R) ∈ T from hRT.symm ▸ mem_univ _
  rw [← show (fun j : J => closure (D j)) = fun j : J => filledHull (C j) from funext fun j => hCl j,
    ← hLC]
  apply subset_antisymm
  · exact union_subset hOuter (iUnion_subset fun j => sdiff_subset.trans ((hIn j j.2).trans sdiff_subset))
  · intro x hx
    by_cases hxi : x ∈ C i
    · exact Or.inl (hCK i hxi)
    · exact hRsub ⟨hx, hxi⟩

end Thurston
