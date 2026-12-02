module

public import Thurston.Cylinder.RayTeichBase
public import Thurston.PartialMap.SplitLiftImages

@[expose] public section

/-! # Marked homeomorphisms preserve curve classes and geometric intersection -/

open Set Function Filter Topology LiZhongQC
open scoped Classical

noncomputable section

namespace Thurston

/-- Restrict a homeomorphism to the complements of corresponding marks. -/
def puncturedHomeomorph {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
    (e : S ≃ₜ T) {A : Finset S} {B : Finset T} (hB : B = A.image e) :
    puncturedOpens A ≃ₜ puncturedOpens B :=
  e.subtype fun x => by
    change x ∉ A ↔ e x ∉ B
    rw [hB, e.injective.mem_finset_image]

/-- The homeomorphism induces a bijection of unoriented homotopy classes. -/
theorem unorientedHomotopic_iff_comp_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {a b : C(Circle, X)} :
    UnorientedHomotopic ((e : C(X, Y)).comp a) ((e : C(X, Y)).comp b) ↔
      UnorientedHomotopic a b := by
  refine ⟨fun h => ?_, fun h => h.comp_target (e : C(X, Y))⟩
  have h' := h.comp_target (e.symm : C(Y, X))
  have he (γ : C(Circle, X)) : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp γ) = γ := by
    ext z
    exact e.symm_apply_apply (γ z)
  rwa [he, he] at h'

private theorem loopInt_comp_homeomorph_le
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a b : C(Circle, X)) :
    loopInt ((e : C(X, Y)).comp a) ((e : C(X, Y)).comp b) ≤ loopInt a b := by
  let u : C(X, Y) := e
  unfold loopInt
  refine le_iInf (fun a' => le_iInf (fun ha => le_iInf (fun b' => le_iInf (fun hb => ?_))))
  have ha' : u.comp a' ∈ loopClass (u.comp a) := ha.comp_target u
  have hb' : u.comp b' ∈ loopClass (u.comp b) := hb.comp_target u
  refine iInf_le_of_le (u.comp a') (iInf_le_of_le ha'
    (iInf_le_of_le (u.comp b') (iInf_le_of_le hb' ?_)))
  have he : {p : Circle × Circle | u (a' p.1) = u (b' p.2)} =
      {p : Circle × Circle | a' p.1 = b' p.2} := by
    ext p
    exact e.injective.eq_iff
  rw [show {p : Circle × Circle | u.comp a' p.1 = u.comp b' p.2} =
    {p : Circle × Circle | u (a' p.1) = u (b' p.2)} from rfl, he]

/-- Geometric intersection is invariant under any ambient homeomorphism. -/
theorem loopInt_comp_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a b : C(Circle, X)) :
    loopInt ((e : C(X, Y)).comp a) ((e : C(X, Y)).comp b) = loopInt a b := by
  refine le_antisymm (loopInt_comp_homeomorph_le e a b) ?_
  have h := loopInt_comp_homeomorph_le e.symm ((e : C(X, Y)).comp a) ((e : C(X, Y)).comp b)
  have he (γ : C(Circle, X)) : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp γ) = γ := by
    ext z
    exact e.symm_apply_apply (γ z)
  rwa [he, he] at h

/-- A marked homeomorphism preserves and reflects the peripheral
condition, including the particular mark approached by the loop. -/
theorem isPeripheralLoop_iff_of_marked_homeomorph
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
    (e : S ≃ₜ T) {A : Finset S} {B : Finset T} (hB : B = A.image e)
    (γ : C(Circle, puncturedOpens A)) :
    IsPeripheralLoop B ((puncturedHomeomorph e hB : C(puncturedOpens A, puncturedOpens B)).comp γ) ↔
      IsPeripheralLoop A γ := by
  let P := puncturedHomeomorph e hB
  let U : C(puncturedOpens A, puncturedOpens B) := P
  let V : C(puncturedOpens B, puncturedOpens A) := P.symm
  constructor
  · rintro ⟨a', ha', h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hB ▸ ha')
    refine ⟨a, ha, fun W hW => ?_⟩
    have hW' : e '' W ∈ 𝓝 (e a) := by
      rw [← e.map_nhds_eq]
      exact image_mem_map hW
    obtain ⟨δ, hδ, hδW⟩ := h _ hW'
    have hback : V.comp (U.comp γ) = γ := by
      apply ContinuousMap.ext
      intro z
      exact P.symm_apply_apply (γ z)
    refine ⟨V.comp δ, ?_, fun z => ?_⟩
    · rw [← hback]
      exact (ContinuousMap.Homotopic.refl V).comp hδ
    · obtain ⟨x, hx, he⟩ := hδW z
      have hEq : e ((V (δ z) : puncturedOpens A) : S) = (δ z : T) :=
        congrArg Subtype.val (P.apply_symm_apply (δ z))
      have hxeq : x = ((V (δ z) : puncturedOpens A) : S) := e.injective (he.trans hEq.symm)
      exact hxeq ▸ hx
  · rintro ⟨a, ha, h⟩
    refine ⟨e a, hB.symm ▸ Finset.mem_image.2 ⟨a, ha, rfl⟩, fun W hW => ?_⟩
    have hW' : e ⁻¹' W ∈ 𝓝 a := e.continuous.continuousAt.preimage_mem_nhds hW
    obtain ⟨δ, hδ, hδW⟩ := h _ hW'
    exact ⟨U.comp δ, (ContinuousMap.Homotopic.refl U).comp hδ, hδW⟩

/-- Carry an essential nonperipheral simple curve to the corresponding
marked surface. -/
def CurveRep.mapMarkedHomeomorph
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
    (e : S ≃ₜ T) {A : Finset S} {B : Finset T} (hB : B = A.image e) (a : CurveRep A) :
    CurveRep B :=
  let P := puncturedHomeomorph e hB
  ⟨(P : C(puncturedOpens A, puncturedOpens B)).comp a.loop, P.injective.comp a.simple,
    isEssentialLoop_comp_homeomorph P a.essential,
    fun hp => a.nonperipheral ((isPeripheralLoop_iff_of_marked_homeomorph e hB a.loop).1 hp)⟩

end Thurston
