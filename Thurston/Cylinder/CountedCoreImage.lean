module

public import Thurston.Cylinder.MarkedCoreBijection
public import Thurston.Modulus.AnnulusImage

@[expose] public section

/-! # Core classes and moduli of the counted cylinder images -/

open Set Function TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y}
  {A : Finset Y} {hV : (V : Set Y) ⊆ puncturedOpens A}

/-- The covering projection recovers the downstairs maximal cylinder image. -/
theorem LiftedMaximalCylinder.image_proj (D : LiftedMaximalCylinder q G V) :
    G '' D.image = D.base.F '' flatStrip D.base.w := by
  change G '' (D.lift.F '' flatStrip D.lift.w) = D.base.F '' flatStrip D.base.w
  rw [image_image, ← D.width]
  exact (show EqOn (G ∘ D.lift.F) D.base.F (flatStrip D.lift.w) from D.proj).image_eq

/-- Two ambient representatives of a lifted cylinder image have the same marked annulus image. -/
theorem LiftedMaximalCylinder.annulus_image_eq {C D : LiftedMaximalCylinder q G V}
    (h : C.image = D.image) : (C.annulus hV).image = (D.annulus hV).image := by
  apply Subtype.val_injective.image_injective
  rw [C.annulus_image hV, D.annulus_image hV, h]

/-- For an essential nonperipheral simple class, the core property survives a
change of annular parametrisation of the same image. -/
theorem ConfAnnulus.hasCore_of_image_eq {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    {C D : ConfAnnulus (puncturedOpens A)} (h : C.image = D.image)
    (α : CurveRep A) (hC : C.HasCore α.loop) : D.HasCore α.loop := by
  have hc (z : Circle) : C.core z ∈ D.image := by
    rw [← h]
    exact ⟨_, C.mem_dom_of_norm C.coreRadius_mem z, rfl⟩
  rcases hC with hC | hC
  · exact D.hasCore_of_loop_inside hπ α.loop C.core α.simple α.essential α.nonperipheral hc hC
  · have he : (reverseLoop C.core).Homotopic α.loop := by
      simpa only [reverseLoop_reverseLoop] using homotopic_reverseLoop hC
    exact D.hasCore_of_loop_inside hπ α.loop (reverseLoop C.core)
      α.simple α.essential α.nonperipheral (fun z => hc z⁻¹) he

/-- The marked core property is intrinsic to the open lifted image. -/
theorem LiftedMaximalCylinder.hasCore_iff_of_image_eq {π : ℂ → Y}
    (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    {C D : LiftedMaximalCylinder q G V} (h : C.image = D.image) (α : CurveRep A) :
    (C.annulus hV).HasCore α.loop ↔ (D.annulus hV).HasCore α.loop :=
  ⟨(ConfAnnulus.hasCore_of_image_eq hπ (LiftedMaximalCylinder.annulus_image_eq h) α),
    (ConfAnnulus.hasCore_of_image_eq hπ (LiftedMaximalCylinder.annulus_image_eq h.symm) α)⟩

/-- The modulus is intrinsic to the open lifted image. -/
theorem LiftedMaximalCylinder.mod_eq_of_image_eq {C D : LiftedMaximalCylinder q G V}
    (h : C.image = D.image) : (C.annulus hV).mod = (D.annulus hV).mod :=
  ConfAnnulus.mod_eq_of_image_eq (LiftedMaximalCylinder.annulus_image_eq h)

end Thurston
