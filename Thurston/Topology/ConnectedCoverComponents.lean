module

public import Thurston.Donor.LocalMap
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-! # Connected components of regular covering spaces -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- On a locally connected base, the restriction of a covering to
an open connected component is a covering, including for infinite fibres. -/
theorem isCoveringMap_connectedComponent
    {E X : Type*} [TopologicalSpace E] [T2Space E] [LocallyConnectedSpace E]
    [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) (a : E) :
    IsCoveringMap (fun z : connectedComponent a => p z) := by
  let T := connectedComponent a
  let q (y : T) := p y
  have hT : IsOpen T := isOpen_connectedComponent
  have hq : Continuous q := hp.continuous.comp continuous_subtype_val
  have hL : IsLocalHomeomorph q :=
    hp.isLocalHomeomorph.comp hT.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  intro x
  obtain ⟨_, V, hxV, hV, _, H, hH⟩ := hp x
  obtain ⟨U, ⟨hU, hxU, hUC⟩, hUV⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (hV.mem_nhds hxV)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUC.isPreconnected
  apply FunctionTheory.isEvenlyCovered_of_sections hU hq (hL.isLocalHomeomorphOn.mono (subset_univ _)) ?_ hxU
  intro y hy
  let v : p ⁻¹' V := ⟨y, hUV hy⟩
  let F (z : U) : p ⁻¹' V := H.symm (⟨z, hUV z.2⟩, (H v).2)
  have hF : Continuous F :=
    H.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
  have hProj (z : U) : p (F z) = z := by
    rw [← hH (F z)]
    change (H (H.symm _)).1.1 = _
    rw [H.apply_symm_apply]
  have hAnchor : F ⟨q y, hy⟩ = v := by
    apply H.injective
    change H (H.symm _) = H v
    rw [H.apply_symm_apply]
    exact Prod.ext (Subtype.ext (hH v).symm) rfl
  have hIn (z : U) : (F z : E) ∈ T := by
    have hc : IsPreconnected (range (fun w : U => (F w : E))) :=
      isPreconnected_range (continuous_subtype_val.comp hF)
    have hyRange : (y : E) ∈ range (fun w : U => (F w : E)) :=
      ⟨⟨q y, hy⟩, congrArg Subtype.val hAnchor⟩
    rw [show T = connectedComponent (y : E) from (connectedComponent_eq y.2)]
    exact hc.subset_connectedComponent hyRange (mem_range_self z)
  refine ⟨⟨fun z => ⟨F z, hIn z⟩, (continuous_subtype_val.comp hF).subtype_mk hIn⟩, hProj, ?_⟩
  intro h
  apply Subtype.ext
  change (F ⟨q y, hy⟩ : E) = (y : E)
  exact congrArg (Subtype.val : (p ⁻¹' V) → E) hAnchor

end Thurston
