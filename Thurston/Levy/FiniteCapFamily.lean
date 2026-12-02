module

public import Thurston.Levy.CapUnion
public import Thurston.Levy.FiniteCoverPlacementObstruction

@[expose] public section

/-! # A finite family of overlapping caps adds no generators -/

open Set Function
noncomputable section

namespace Thurston

/-- Attaching finitely many open caps preserves surjectivity on the
fundamental group if every cap has its loops carried by its overlap with
the core, and intersections of different caps lie in the core. -/
theorem surjective_fundamentalGroup_of_finite_cap_family
    {I X : Type*} [Finite I] [TopologicalSpace X] (K : Set X) (V : I → Set X)
    (hK : IsOpen K) (hcK : IsPathConnected K) (hV : ∀ i, IsOpen (V i))
    (hcV : ∀ i, IsPathConnected (V i)) (hcKV : ∀ i, IsPathConnected (K ∩ V i))
    (hinter : ∀ {i j}, i ≠ j → V i ∩ V j ⊆ K)
    (hx : ∀ i, ∃ x : ↥(K ∩ V i), Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_right : K ∩ V i ⊆ V i)) x))
    (hcover : K ∪ (⋃ i, V i) = univ) (y : K) :
    Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal K) y) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let U (s : Finset I) := K ∪ ⋃ i ∈ s, V i
  have hKU (s : Finset I) : K ⊆ U s := subset_union_left
  have hOpen (s : Finset I) : IsOpen (U s) :=
    hK.union (isOpen_iUnion fun i => isOpen_iUnion fun (_ : i ∈ s) => hV i)
  have hEmpty : U ∅ = K := by simp [U]
  have hStep (s : Finset I) (i : I) : U (insert i s) = U s ∪ V i := by
    ext z
    simp only [U, mem_union, mem_iUnion, exists_prop, Finset.mem_insert]
    aesop
  have hInter (s : Finset I) (i : I) (hi : i ∉ s) : U s ∩ V i = K ∩ V i := by
    apply subset_antisymm _ (inter_subset_inter_left _ (hKU s))
    rintro z ⟨hz, hiV⟩
    rcases hz with hz | hz
    · exact ⟨hz, hiV⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨hjs, hjV⟩ := mem_iUnion.1 hj
      have hji : j ≠ i := fun h => hi (h ▸ hjs)
      exact ⟨hinter hji ⟨hjV, hiV⟩, hiV⟩
  have hRun (s : Finset I) : IsPathConnected (U s) ∧
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion (hKU s)) y) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨hEmpty.symm ▸ hcK, ?_⟩
      let H : K ≃ₜ U ∅ := Homeomorph.setCongr hEmpty.symm
      have hH : (H : C(K, U ∅)) = ContinuousMap.inclusion (hKU ∅) := by
        ext v
        rfl
      rw [← hH]
      intro g
      obtain ⟨a, ha⟩ := (FundamentalGroup.homeomorphMulEquiv H y).surjective g
      exact ⟨a, by simpa only [FundamentalGroup.homeomorphMulEquiv_apply,
        FundamentalGroup.mapOfEq_rfl] using ha⟩
    | @insert i s hi ih =>
      obtain ⟨hc, hsurj⟩ := ih
      have hcUV : IsPathConnected (U s ∩ V i) := (hInter s i hi).symm ▸ hcKV i
      refine ⟨(hStep s i).symm ▸ hc.union (hcV i) hcUV.nonempty, ?_⟩
      obtain ⟨x, hxs⟩ := hx i
      let j : C(↥(K ∩ V i), ↥(U s ∩ V i)) :=
        ContinuousMap.inclusion (inter_subset_inter_left _ (hKU s))
      let k : C(↥(U s ∩ V i), V i) := ContinuousMap.inclusion inter_subset_right
      have he : k.comp j = ContinuousMap.inclusion (inter_subset_right : K ∩ V i ⊆ V i) := by
        ext z
        rfl
      rw [← he, FundamentalGroup.map_comp] at hxs
      let a : C(K, U s) := ContinuousMap.inclusion (hKU s)
      let b : C(U s, ↥(U s ∪ V i)) := ContinuousMap.inclusion subset_union_left
      let H : (U s ∪ V i : Set X) ≃ₜ U (insert i s) := Homeomorph.setCongr (hStep s i).symm
      have hB : Surjective (FundamentalGroup.map b (a y)) :=
        surjective_fundamentalGroup_inclusion_union_cap (hOpen s) (hV i) hc (hcV i) hcUV
          (j x) (Surjective.of_comp hxs) (a y)
      have hcomp : ((H : C(↥(U s ∪ V i), U (insert i s))).comp b).comp a = ContinuousMap.inclusion (hKU (insert i s)) := by
        ext z
        rfl
      have hH : Surjective (FundamentalGroup.map (H : C(↥(U s ∪ V i), U (insert i s))) (b (a y))) := by
        intro g
        obtain ⟨w, hw⟩ := (FundamentalGroup.homeomorphMulEquiv H (b (a y))).surjective g
        exact ⟨w, by simpa only [FundamentalGroup.homeomorphMulEquiv_apply,
          FundamentalGroup.mapOfEq_rfl] using hw⟩
      rw [← hcomp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
      exact (hH.comp hB).comp hsurj
  have hFull : U Finset.univ = univ := by simpa [U] using hcover
  let H : U Finset.univ ≃ₜ X := (Homeomorph.setCongr hFull).trans (Homeomorph.Set.univ X)
  let j : C(K, U Finset.univ) := ContinuousMap.inclusion (hKU _)
  have hcomp : (H : C(U Finset.univ, X)).comp j = ContinuousMap.subtypeVal K := by
    ext z
    rfl
  have hH : Surjective (FundamentalGroup.map (H : C(U Finset.univ, X)) (j y)) := by
    intro g
    obtain ⟨w, hw⟩ := (FundamentalGroup.homeomorphMulEquiv H (j y)).surjective g
    exact ⟨w, by simpa only [FundamentalGroup.homeomorphMulEquiv_apply,
      FundamentalGroup.mapOfEq_rfl] using hw⟩
  rw [← hcomp, FundamentalGroup.map_comp]
  exact hH.comp (hRun Finset.univ).2

end Thurston
