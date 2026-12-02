module

public import Thurston.Levy.WholeCoreCover

@[expose] public section

/-! # A local section over a monodromy-generating neighbourhood -/

open Set Function

namespace Thurston

/-- A section on a pointed subspace generating all monodromy forces a
path-connected covering to have degree one. -/
theorem exists_homeomorph_of_section_of_surjective_fundamentalGroup
    {B E X : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] [PathConnectedSpace X]
    {q : E → X} (hq : IsCoveringMap q)
    {s : C(B, E)} {i : C(B, X)} (hsi : q ∘ s = i)
    (b : B) (hπ : Surjective (FundamentalGroup.map i b)) :
    ∃ e : E ≃ₜ X, ⇑e = q := by
  let e₀ : q ⁻¹' {i b} := ⟨s b, congrFun hsi b⟩
  have hsub : ∀ y : q ⁻¹' {i b}, y = e₀ := by
    have heq : q ∘ s = i ∘ id := hsi
    let b₀ : (id : B → B) ⁻¹' {b} := ⟨b, rfl⟩
    have hid : IsCoveringMap (id : B → B) := by
      intro z
      apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := PUnit.{1})
      refine ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, ?_, ?_⟩
      · exact (Homeomorph.prodUnique (↥(univ : Set B)) PUnit.{1}).symm
      · intro x
        rfl
    intro y
    obtain ⟨w, hw⟩ := surjective_on_fibre_of_surjective_fundamentalGroup
      hid hq heq b₀ hπ y
    have hw' : (w : B) = b := w.2
    exact Subtype.ext (hw.symm.trans (congrArg s hw'))
  have hfibre (x : X) : ∃ y : q ⁻¹' {x}, ∀ z : q ⁻¹' {x}, z = y := by
    let γ : Path.Homotopic.Quotient (i b) x := .mk (PathConnectedSpace.somePath (i b) x)
    refine ⟨hq.monodromy γ e₀, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := (hq.monodromy_bijective γ).2 z
    exact congrArg (hq.monodromy γ) (hsub w)
  have hqB : Bijective q := by
    constructor
    · intro x y h
      obtain ⟨z, hz⟩ := hfibre (q x)
      let tx : q ⁻¹' {q x} := ⟨x, rfl⟩
      let ty : q ⁻¹' {q x} := ⟨y, h.symm⟩
      exact congrArg Subtype.val ((hz tx).trans (hz ty).symm)
    · intro x
      obtain ⟨y, -⟩ := hfibre x
      exact ⟨y, y.2⟩
  exact ⟨(Equiv.ofBijective q hqB).toHomeomorphOfContinuousOpen hq.continuous hq.isOpenMap, rfl⟩

end Thurston
