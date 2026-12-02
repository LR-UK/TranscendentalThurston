module

public import Thurston.PartialMap.EmbeddedLiftHomotopy
public import Thurston.Topology.SimpleLoopPower

@[expose] public section

/-! # Closed-lift images and free homotopy -/

open Set Function Topology

noncomputable section

namespace Thurston

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A simple parametrised finite-degree lift of a simple target curve. -/
structure ClosedCircleLift (p : E → X) (β : C(Circle, X)) where
  loop : C(Circle, E)
  simple : Injective loop
  degree : ℕ
  degree_pos : 0 < degree
  projection : ∀ z, p (loop z) = β (circlePower (degree : ℤ) z)

variable {p : E → X} {β γ : C(Circle, X)}

namespace ClosedCircleLift

/-- The transported lift follows the given free homotopy on the target. -/
theorem exists_transport (cov : IsCoveringMap p) (L : ClosedCircleLift p β)
    (H : β.Homotopy γ) (hγ : Injective γ) :
    ∃ L' : ClosedCircleLift p γ, ∃ F : L.loop.Homotopy L'.loop,
      L'.degree = L.degree ∧ ∀ t z, p (F (t, z)) = H (t, circlePower (L.degree : ℤ) z) := by
  obtain ⟨f, F, hF, hf, hp⟩ := cov.exists_homotopic_injective_lift_comp H
    (circlePower (L.degree : ℤ)) (funext L.projection) L.simple hγ
  exact ⟨⟨f, hf, L.degree, L.degree_pos, congrFun hp⟩, F, rfl, hF⟩

/-- Equal initial lift images have equal ending images after the same target homotopy. -/
theorem range_eq_of_transport (cov : IsCoveringMap p) (hβ : Injective β) (H : β.Homotopy γ)
    {L M : ClosedCircleLift p β} {L' M' : ClosedCircleLift p γ}
    (F : L.loop.Homotopy L'.loop) (G : M.loop.Homotopy M'.loop)
    (hF : ∀ t z, p (F (t, z)) = H (t, circlePower (L.degree : ℤ) z))
    (hG : ∀ t z, p (G (t, z)) = H (t, circlePower (M.degree : ℤ) z))
    (h : range L.loop = range M.loop) :
    range L'.loop = range M'.loop := by
  have hpoint (z w : Circle) (hzw : L.loop z = M.loop w) : L'.loop z = M'.loop w := by
    have ha := hβ ((L.projection z).symm.trans ((congrArg p hzw).trans (M.projection w)))
    have heq : (fun t : unitInterval => F (t, z)) = fun t => G (t, w) :=
      cov.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (funext fun t => (hF t z).trans ((congrArg (fun b => H (t, b)) ha).trans (hG t w).symm))
        0 ((F.apply_zero z).trans (hzw.trans (G.apply_zero w).symm))
    exact (F.apply_one z).symm.trans ((congrFun heq 1).trans (G.apply_one w))
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ : L.loop z ∈ range M.loop := h ▸ mem_range_self z
    exact ⟨w, (hpoint z w hw.symm).symm⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz⟩ : M.loop w ∈ range L.loop := h.symm ▸ mem_range_self w
    exact ⟨z, hpoint z w hz⟩

/-- Reverse both the target and the lift, retaining the positive degree. -/
def reverse (L : ClosedCircleLift p β) : ClosedCircleLift p (reverseLoop β) where
  loop := reverseLoop L.loop
  simple := L.simple.comp inv_injective
  degree := L.degree
  degree_pos := L.degree_pos
  projection z := by simpa [reverseLoop, circlePower] using L.projection z⁻¹

theorem range_reverse (L : ClosedCircleLift p β) : range L.reverse.loop = range L.loop := by
  change range (L.loop ∘ Inv.inv) = range L.loop
  rw [range_comp, inv_surjective.range_eq, image_univ]

end ClosedCircleLift

/-- The distinct images of finite-degree closed lifts of a simple target loop. -/
def ClosedCircleLiftImage (p : E → X) (β : C(Circle, X)) :=
  { C : Set E // ∃ L : ClosedCircleLift p β, range L.loop = C }

namespace ClosedCircleLiftImage

/-- A representative used to express the degree and marked class of this lift. -/
def choose (C : ClosedCircleLiftImage p β) : ClosedCircleLift p β := C.2.choose

theorem range_choose (C : ClosedCircleLiftImage p β) : range C.choose.loop = C.1 := C.2.choose_spec

/-- Transport a closed lift image along a homotopy of the target loop. -/
def transport (cov : IsCoveringMap p) (H : β.Homotopy γ) (hγ : Injective γ)
    (C : ClosedCircleLiftImage p β) : ClosedCircleLiftImage p γ :=
  let L := (C.choose.exists_transport cov H hγ).choose
  ⟨range L.loop, L, rfl⟩

/-- Transport along the reverse homotopy recovers the original lift image. -/
theorem transport_symm_transport (cov : IsCoveringMap p) (H : β.Homotopy γ)
    (hβ : Injective β) (hγ : Injective γ) (C : ClosedCircleLiftImage p β) :
    (C.transport cov H hγ).transport cov H.symm hβ = C := by
  let L := C.choose
  let M := (L.exists_transport cov H hγ).choose
  let C' := C.transport cov H hγ
  let N := (C'.choose.exists_transport cov H.symm hβ).choose
  obtain ⟨F, hdeg, hF⟩ := (L.exists_transport cov H hγ).choose_spec
  obtain ⟨G, -, hG⟩ := (C'.choose.exists_transport cov H.symm hβ).choose_spec
  have hF' (t : unitInterval) (z : Circle) :
      p (F.symm (t, z)) = H.symm (t, circlePower (M.degree : ℤ) z) := by
    rw [show M.degree = L.degree from hdeg]
    exact hF _ _
  have h : range C'.choose.loop = range M.loop := C'.range_choose
  apply Subtype.ext
  change range N.loop = C.1
  exact (ClosedCircleLift.range_eq_of_transport cov hγ H.symm G F.symm hG hF' h).trans C.range_choose

/-- Free homotopy gives a bijection of the distinct finite closed lift images. -/
def equivOfHomotopy (cov : IsCoveringMap p) (H : β.Homotopy γ)
    (hβ : Injective β) (hγ : Injective γ) :
    ClosedCircleLiftImage p β ≃ ClosedCircleLiftImage p γ where
  toFun := transport cov H hγ
  invFun := transport cov H.symm hβ
  left_inv := transport_symm_transport cov H hβ hγ
  right_inv C := by
    simpa only [ContinuousMap.Homotopy.symm_symm] using transport_symm_transport cov H.symm hγ hβ C

end ClosedCircleLiftImage

end Thurston

