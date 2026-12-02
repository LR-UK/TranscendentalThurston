module

public import Thurston.Levy.CapFundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

@[expose] public section

/-! # Capping a bordered region without adding generators -/

open Set Function Topology
noncomputable section

namespace Thurston

/-- A subset of an ambient region agrees with its full preimage in that
region, as a topological space. -/
private def homeomorph_preimage_subtype {X : Type*} [TopologicalSpace X]
    {A B : Set X} (h : A ⊆ B) : A ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun a := ⟨⟨a, h a.2⟩, a.2⟩
  invFun z := ⟨z.1.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Adjoining an open cap whose loops are carried by the overlap gives a
surjective map on fundamental groups, based at any point of the
original open region. -/
theorem surjective_fundamentalGroup_inclusion_union_cap
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAo : IsOpen A) (hBo : IsOpen B)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (x : ↥(A ∩ B))
    (hcap : Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)) x))
    (y : A) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ B)) y) := by
  let U := A ∪ B
  let A' : Set U := Subtype.val ⁻¹' A
  let B' : Set U := Subtype.val ⁻¹' B
  let eA : A ≃ₜ A' := homeomorph_preimage_subtype subset_union_left
  let eB : B ≃ₜ B' := homeomorph_preimage_subtype subset_union_right
  let eAB : (A ∩ B : Set X) ≃ₜ (A' ∩ B' : Set U) :=
    homeomorph_preimage_subtype (inter_subset_left.trans subset_union_left)
  have hpath {J : Set U} {K : Set X} (e : K ≃ₜ J) (hK : IsPathConnected K) :
      IsPathConnected J := by
    letI : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.1 hK
    exact isPathConnected_iff_pathConnectedSpace.2 e.pathConnectedSpace
  let x' : U := ⟨x, Or.inl x.2.1⟩
  have hxA : x' ∈ A' := x.2.1
  have hxB : x' ∈ B' := x.2.2
  let j : C(↥(A ∩ B), B) := ContinuousMap.inclusion inter_subset_right
  let j' : C(↥(A' ∩ B'), B') := ContinuousMap.inclusion inter_subset_right
  have heq : j'.comp (eAB : C(_, _)) = (eB : C(B, B')).comp j := by
    ext z
    rfl
  have hcap' : Surjective (FundamentalGroup.map j' ⟨x', hxA, hxB⟩) := by
    have hr : Surjective (FundamentalGroup.map (eB : C(B, B')) (j x)) := by
      intro g
      obtain ⟨u, hu⟩ := (FundamentalGroup.homeomorphMulEquiv eB (j x)).surjective g
      exact ⟨u, by simpa only [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl] using hu⟩
    have hs : Surjective (FundamentalGroup.map ((eB : C(B, B')).comp j) x) := by
      rw [FundamentalGroup.map_comp]
      exact hr.comp hcap
    rw [← heq, FundamentalGroup.map_comp] at hs
    exact Surjective.of_comp hs
  have hcover : interior A' ∪ interior B' = univ := by
    rw [(hAo.preimage continuous_subtype_val).interior_eq,
      (hBo.preimage continuous_subtype_val).interior_eq]
    ext z
    exact iff_of_true z.2 (mem_univ _)
  let i : C(A, U) := ContinuousMap.inclusion subset_union_left
  have hs' := surjective_fundamentalGroup_of_cap_cover hxA hxB hcover
    (hpath eA hA) (hpath eB hB) (hpath eAB hAB) hcap'
  let a : A := ⟨x, x.2.1⟩
  have hcomp : (ContinuousMap.subtypeVal A').comp (eA : C(_, _)) = i := by
    ext z
    rfl
  have hsA : Surjective (FundamentalGroup.map i a) := by
    rw [← hcomp, FundamentalGroup.map_comp]
    have hs'' : Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A') (eA a)) := hs'
    have heA : Surjective (FundamentalGroup.map (eA : C(A, A')) a) := by
      intro g
      obtain ⟨u, hu⟩ := (FundamentalGroup.homeomorphMulEquiv eA a).surjective g
      exact ⟨u, by simp only [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl] at hu; exact hu⟩
    exact hs''.comp heA
  letI : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hA
  exact FundamentalGroup.map_surjective_of_path i (PathConnectedSpace.somePath a y) hsA

end Thurston
