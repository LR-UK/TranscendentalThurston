module

/- Copyright (c) 2026 Lasse Rempe. Released under Apache 2.0 licence; see LICENSE.
Ported to the Thurston project from BoundedWandering `Surfaces/BKL/PuncturedCovers.lean`. -/
public import Thurston.Donor.ELC.PuncturedDisc
public import Thurston.Donor.LocalMap

@[expose] public section

/-! # Connected components of coverings over plane domains and punctured discs

A connected component of a covering of an open plane domain is again a covering. In particular
every connected component of a covering of the punctured disc is a covering, so the
punctured-disc dichotomy applies to it. -/

open Set Function Metric Topology
open FunctionTheory

namespace SurfaceDynamics.BKL
theorem coveringOn_connectedComponentIn_to_plane
    {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyConnectedSpace E]
    {f : E → ℂ} {U : Set ℂ} (hf : Continuous f) (hU : IsOpen U)
    (hc : IsCoveringMapOn f U) (e₀ : E) :
    IsCoveringMapOn (fun z : connectedComponentIn (f ⁻¹' U) e₀ => f z) U := by
  let T := connectedComponentIn (f ⁻¹' U) e₀
  have hT : IsOpen T := (hU.preimage hf).connectedComponentIn
  let p : T → ℂ := fun z => f z
  have hpcont : Continuous p := hf.comp continuous_subtype_val
  have hplocal : IsLocalHomeomorph p :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
      hc.isLocalHomeomorphOn.comp hT.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => connectedComponentIn_subset (f ⁻¹' U) e₀ z.2)
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
  let V := ball y r
  let : ContractibleSpace V := (convex_ball y r).contractibleSpace ⟨y, mem_ball_self hr⟩
  let : LocallyPathConnectedSpace V := isOpen_ball.locallyPathConnectedSpace
  apply isEvenlyCovered_of_sections (U := V) isOpen_ball hpcont
    (hplocal.isLocalHomeomorphOn.mono (subset_univ _)) _ (mem_ball_self hr)
  intro e he
  let q : C(V, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ := hc.existsUnique_continuousMap_lifts q
    (a₀ := ⟨f e, he⟩) (e₀ := (e : E)) rfl (fun v => hball v.2)
  have hsrange : range s ⊆ f ⁻¹' U := by
    rintro _ ⟨v, rfl⟩
    change f (s v) ∈ U
    rw [show f (s v) = (v : ℂ) from congrFun hs v]
    exact hball v.2
  have hsmem (v : V) : s v ∈ T := by
    have hsub := (isPreconnected_range s.continuous).subset_connectedComponentIn
      (show (e : E) ∈ range s from ⟨⟨f e, he⟩, hs₀⟩) hsrange
    have hv := hsub (mem_range_self v)
    rwa [← connectedComponentIn_eq e.2] at hv
  refine ⟨⟨fun v => ⟨s v, hsmem v⟩, s.continuous.subtype_mk hsmem⟩, ?_, ?_⟩
  · intro v
    exact congrFun hs v
  · intro _
    exact Subtype.ext hs₀

theorem covering_connectedComponentIn_to_plane
    {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyConnectedSpace E]
    {f : E → ℂ} {U : Set ℂ} (hf : Continuous f) (hU : IsOpen U)
    (hc : IsCoveringMapOn f U) (e₀ : E) :
    IsCoveringMap (fun z : connectedComponentIn (f ⁻¹' U) e₀ =>
      (⟨f z, connectedComponentIn_subset (f ⁻¹' U) e₀ z.2⟩ : U)) := by
  let T := connectedComponentIn (f ⁻¹' U) e₀
  let p : T → ℂ := fun z => f z
  let e : T ≃ₜ (p ⁻¹' U) :=
    { toFun := fun z => ⟨z, connectedComponentIn_subset (f ⁻¹' U) e₀ z.2⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact (coveringOn_connectedComponentIn_to_plane hf hU hc e₀).isCoveringMap_restrictPreimage.comp_homeomorph e



theorem covering_connectedComponent_puncturedDisc
    {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyConnectedSpace E]
    {p : E → puncturedUnitDisc} (hp : IsCoveringMap p) (e₀ : E) :
    IsCoveringMap (fun z : connectedComponent e₀ => p z) := by
  let f : E → ℂ := Subtype.val ∘ p
  have hf : Continuous f := continuous_subtype_val.comp hp.continuous
  have hc : IsCoveringMapOn f puncturedUnitDisc := by
    intro z hz
    exact (IsEvenlyCovered.subtypeVal_comp (puncturedUnitDisc : Set ℂ)
      puncturedUnitDisc.isOpen (f := p) (hp ⟨z, hz⟩)).to_isEvenlyCovered_preimage
  have hpre : f ⁻¹' (puncturedUnitDisc : Set ℂ) = univ :=
    eq_univ_of_forall (fun z => (p z).2)
  have heq : connectedComponentIn (f ⁻¹' (puncturedUnitDisc : Set ℂ)) e₀ =
      connectedComponent e₀ := by rw [hpre, connectedComponentIn_univ]
  have hh := (covering_connectedComponentIn_to_plane hf puncturedUnitDisc.isOpen hc e₀).comp_homeomorph
    (Homeomorph.setCongr heq.symm)
  exact hh


end SurfaceDynamics.BKL
