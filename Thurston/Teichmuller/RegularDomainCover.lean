module

public import Thurston.Cylinder.CaseERay
public import Thurston.Teichmuller.Descent

@[expose] public section

/-! # The local covering in the ambient regular domain -/

open Set Topology Filter Function SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] {f : LocalMap S} {A : Set S}

theorem mem_regDomain_of_source (f : LocalMap S) (A : Set S) (x : f.source) :
    (x : S) ∈ regDomain f A ↔ f.map x ∈ Aᶜ := by
  change (x : S) ∈ (f.source : Set S) ∧ f.totalize x ∈ Aᶜ ↔ _
  rw [f.totalize_eq x.2]
  exact and_iff_right x.2

/-- The ambient regular domain is equivalent to the regular restriction
of the map on its original open source. -/
def regularDomainHomeomorph (f : LocalMap S) (A : Set S) :
    regDomain f A ≃ₜ f.map ⁻¹' Aᶜ where
  toFun x := ⟨⟨x, x.2.1⟩, (mem_regDomain_of_source f A ⟨x, x.2.1⟩).1 x.2⟩
  invFun y := ⟨y.1, (mem_regDomain_of_source f A y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
/-- The totalized map has injective neighbourhoods at every point
away from marked values in the original domain. -/
theorem locallyInjOn_regDomain (hf : Continuous f.map) (hAc : IsClosed A)
    (hA : f.singularValues ⊆ A) :
    ∀ x ∈ regDomain f A, ∃ W ∈ 𝓝 x, InjOn f.totalize W := by
  classical
  let e := regularDomainHomeomorph f A
  let p := (Aᶜ).restrictPreimage f.map ∘ e
  have hp : IsCoveringMap p := (f.isCoveringMap_restrictPreimage_compl_marks hA).comp_homeomorph e
  have he (x : S) (hx : x ∈ regDomain f A) : (p ⟨x, hx⟩ : S) = f.totalize x :=
    (f.totalize_eq hx.1).symm
  have hV := isOpen_regDomain hf hAc
  intro x hx
  obtain ⟨E, hEx, hE⟩ := hp.isLocalHomeomorph ⟨x, hx⟩
  refine ⟨Subtype.val '' E.source,
    ((IsOpen.isOpenEmbedding_subtypeVal hV).isOpenMap _ E.open_source).mem_nhds ⟨_, hEx, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hEq : p a = p b := Subtype.ext ((he a a.2).trans (hab.trans (he b b.2).symm))
  rw [hE] at hEq
  exact congrArg Subtype.val (E.injOn ha hb hEq)
/-- Openness on the genuine domain translates to images of ambient
open sets contained in the domain. -/
theorem LocalMap.isOpen_image_totalize_of_subset (f : LocalMap S) (hf : IsOpenMap f.map)
    {W : Set S} (hW : IsOpen W) (hsub : W ⊆ (f.source : Set S)) :
    IsOpen (f.totalize '' W) := by
  have he : f.map '' ((Subtype.val : f.source → S) ⁻¹' W) = f.totalize '' W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, f.totalize_eq x.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, (f.totalize_eq (hsub hx)).symm⟩
  rw [← he]
  exact hf _ (hW.preimage continuous_subtype_val)

end Thurston
