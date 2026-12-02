module

public import Thurston.Levy.FiniteCoverPlacementObstruction
public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Topology.Covering.PuncturedDisc

@[expose] public section

/-! # Cap attachment and the fundamental group of the punctured target -/

open Set Function Topology Metric

noncomputable section

namespace Thurston

/-- Gluing in a region whose loops already come from the overlap adds no
generators to the fundamental group. -/
theorem surjective_fundamentalGroup_of_cap_cover
    {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X} (hxA : x ∈ A) (hxB : x ∈ B)
    (hcover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hcap : Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B))
      ⟨x, hxA, hxB⟩)) :
    Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩) := by
  let jA : C(↥(A ∩ B), A) := ContinuousMap.inclusion inter_subset_left
  let jB : C(↥(A ∩ B), B) := ContinuousMap.inclusion inter_subset_right
  let iA := ContinuousMap.subtypeVal A
  let iB := ContinuousMap.subtypeVal B
  let y : ↥(A ∩ B) := ⟨x, hxA, hxB⟩
  have hr : (FundamentalGroup.map iB ⟨x, hxB⟩).range ≤
      (FundamentalGroup.map iA ⟨x, hxA⟩).range := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := hcap g
    refine ⟨FundamentalGroup.map jA y γ, ?_⟩
    change ((FundamentalGroup.map iA (jA y)).comp (FundamentalGroup.map jA y)) γ =
      ((FundamentalGroup.map iB (jB y)).comp (FundamentalGroup.map jB y)) γ
    have hmaps :
        (FundamentalGroup.map iA (jA y)).comp (FundamentalGroup.map jA y) =
          (FundamentalGroup.map iB (jB y)).comp (FundamentalGroup.map jB y) :=
      (FundamentalGroup.map_comp iA jA y).symm.trans (FundamentalGroup.map_comp iB jB y)
    exact DFunLike.congr_fun hmaps γ
  rw [← MonoidHom.range_eq_top]
  change (FundamentalGroup.map iA ⟨x, hxA⟩).range = ⊤
  exact (sup_eq_left.2 hr).symm.trans
    (TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top hcover hA hB hAB hxA hxB)

/-- A collar containing the circle of radius one half already carries
every based loop class of the punctured unit disc. -/
theorem surjective_fundamentalGroup_of_puncturedDisc_collar
    {A : Set (↥(ball (0 : ℂ) 1 \ {0}))}
    (hA : range TauCeti.puncturedDiscCircle ⊆ A) :
    Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A)
      ⟨TauCeti.puncturedDiscBasepoint, hA ⟨0, TauCeti.puncturedDiscCircle.source⟩⟩) := by
  let b := TauCeti.puncturedDiscBasepoint
  let γ := TauCeti.puncturedDiscCircle
  let x : A := ⟨b, hA ⟨0, γ.source⟩⟩
  let i := ContinuousMap.subtypeVal A
  let γA : Path x x := γ.codRestrict (fun t => hA (mem_range_self t))
  let c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hc : c ∈ (FundamentalGroup.map i x).range := by
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γA), ?_⟩
    rw [TauCeti.FundamentalGroup.map_fromPath]
    apply congrArg (fun p : Path b b =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    exact Path.map_codRestrict (x := x) (y := x) γ (fun t => hA ⟨t, rfl⟩)
  rw [← MonoidHom.range_eq_top]
  change (FundamentalGroup.map i x).range = ⊤
  exact top_unique (le_of_eq TauCeti.zpowers_puncturedDiscCircle_eq_top.symm |>.trans
    (Subgroup.zpowers_le.2 hc))

end Thurston
