module

public import Thurston.Topology.SphereAxisPacking
public import Thurston.Topology.MarkedCurveTransport

@[expose] public section

/-! # Invariance of the packing bound under marked coordinates -/

open Function LiZhongQC
open scoped Classical

namespace Thurston

/-- Moving the ambient marked surface by a homeomorphism preserves
a packing bound for pairwise zero intersection. -/
theorem curveClassPackingBound_of_marked_homeomorph
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
    (e : S ≃ₜ T) {A : Finset S} {B : Finset T} (hB : B = A.image e)
    {r : ℕ} (hpack : CurveClassPackingBound B r) : CurveClassPackingBound A r := by
  classical
  intro n c hc hz
  let E := puncturedHomeomorph e hB
  let d (i : Fin n) : SimpleClass B := Quotient.mk _ ((c i).out.mapMarkedHomeomorph e hB)
  have hd : Injective d := by
    intro i j he
    have h : UnorientedHomotopic ((E : C(puncturedOpens A, puncturedOpens B)).comp (c i).out.loop)
        ((E : C(puncturedOpens A, puncturedOpens B)).comp (c j).out.loop) := Quotient.exact he
    have h' := (unorientedHomotopic_iff_comp_homeomorph E).1 h
    exact hc ((Quotient.out_eq (c i)).symm.trans ((Quotient.sound h').trans (Quotient.out_eq (c j))))
  apply hpack n d hd
  intro i j hij
  change loopInt ((E : C(puncturedOpens A, puncturedOpens B)).comp (c i).out.loop)
    ((E : C(puncturedOpens A, puncturedOpens B)).comp (c j).out.loop) = 0
  rw [loopInt_comp_homeomorph]
  exact (congrArg₂ (fun a b : SimpleClass A => a.int b) (Quotient.out_eq (c i))
    (Quotient.out_eq (c j))).trans (hz i j hij)

/-- A marked surface homeomorphic to the sphere, with a marked point
sent to infinity, satisfies the sharp sphere packing bound. -/
theorem sphere_curveClassPackingBound_of_marked_homeomorph
    {S : Type*} [TopologicalSpace S] [T2Space S] (e : S ≃ₜ OnePoint ℂ)
    {A : Finset S} {a : S} (ha : a ∈ A) (he : e a = OnePoint.infty) :
    CurveClassPackingBound A (A.card - 3) := by
  classical
  let B := A.image e
  have hb : OnePoint.infty ∈ B := Finset.mem_image.2 ⟨a, ha, he⟩
  have hcard : B.card = A.card := Finset.card_image_of_injective A e.injective
  exact curveClassPackingBound_of_marked_homeomorph e rfl
    (hcard ▸ sphere_curveClassPackingBound_of_infty_mem hb)

end Thurston

