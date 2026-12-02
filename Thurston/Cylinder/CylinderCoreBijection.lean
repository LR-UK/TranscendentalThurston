module

public import Thurston.Cylinder.CylinderFromCore
public import Thurston.Cylinder.LiftCoreImage
public import Thurston.PartialMap.ClosedLiftHomotopy

@[expose] public section

/-! # Counting cylinder lifts by their closed core components -/

open Set Function Complex Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Distinct images of finite-degree flat lifts of one given downstairs chart. -/
def flatCylinderLiftImages {q : X → ℂ → ℂ} (D : FlatCylChart q) (G : Y → X) :=
  { C : Set Y // ∃ (E : FlatCylChart (pbQD q G)) (d : ℕ),
    0 < d ∧ E.w = D.w ∧ E.ℓ = d * D.ℓ ∧
      (∀ z ∈ flatStrip E.w, G (E.F z) = D.F z) ∧ E.F '' flatStrip E.w = C }

/-- Distinct finite lifts of a given cylinder are in bijection with distinct closed
lifts of its chosen horizontal core. The core image is obtained by intersection
with the preimage of that core. -/
theorem exists_equiv_flatCylinderLiftImages_closedCoreLifts {q : X → ℂ → ℂ}
    (D : FlatCylChart q) {G : Y → X} (hcov : IsCoveringMap G)
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {β : C(Circle, X)}
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I)) :
    ∃ e : flatCylinderLiftImages D G ≃ ClosedCircleLiftImage G β,
      ∀ C, (e C).1 = C.1 ∩ G ⁻¹' range β := by
  have hmem (C : flatCylinderLiftImages D G) :
      ∃ L : ClosedCircleLift G β, range L.loop = C.1 ∩ G ⁻¹' range β := by
    obtain ⟨E, d, hd, hw, hℓ, hproj, hC⟩ := C.2
    obtain ⟨a, hai, -, ha⟩ := E.exists_horizontalLoop (hw.symm ▸ hh)
    have hπ (z : Circle) : G (a z) = β (circlePower (d : ℤ) z) := by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
        ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
      rw [ha, hproj, circlePower_exp, hβ]
      · congr 1
        rw [hℓ]
        push_cast
        ring
      · change ((E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I).im ∈ Ioo 0 E.w
        simpa [Complex.add_im, Complex.mul_im, hw] using hh
    exact ⟨⟨a, hai, d, hd, hπ⟩, (range_horizontalLoop_eq_image_inter D E hw hproj hh ha hβ).trans
      (congrArg (fun S => S ∩ G ⁻¹' range β) hC)⟩
  let toCore (C : flatCylinderLiftImages D G) : ClosedCircleLiftImage G β :=
    ⟨C.1 ∩ G ⁻¹' range β, hmem C⟩
  refine ⟨Equiv.ofBijective toCore ⟨?_, ?_⟩, fun C => rfl⟩
  · intro C C' he
    have hcore : C.1 ∩ G ⁻¹' range β = C'.1 ∩ G ⁻¹' range β :=
      congrArg (fun V : ClosedCircleLiftImage G β => V.1) he
    obtain ⟨y, hy⟩ : (C.1 ∩ G ⁻¹' range β).Nonempty := by
      obtain ⟨L, hL⟩ := hmem C
      exact ⟨L.loop 1, hL ▸ mem_range_self 1⟩
    have hy' := hcore ▸ hy
    obtain ⟨E, _, -, hw, -, hπ, hE⟩ := C.2
    obtain ⟨E', _, -, hw', -, hπ', hE'⟩ := C'.2
    have hc : IsCoveringMap (fun y : (univ : Set Y) => G y) :=
      hcov.comp_homeomorph (Homeomorph.Set.univ Y)
    have hEc : ContinuousOn E.F (flatStrip D.w) := fun z hz =>
      (E.vert z (hw.symm ▸ hz)).1.continuousWithinAt
    have hEc' : ContinuousOn E'.F (flatStrip D.w) := fun z hz =>
      (E'.vert z (hw'.symm ▸ hz)).1.continuousWithinAt
    have hCI : E.F '' flatStrip D.w = C.1 :=
      (congrArg (fun w : ℝ => E.F '' flatStrip w) hw).symm.trans hE
    have hCI' : E'.F '' flatStrip D.w = C'.1 :=
      (congrArg (fun w : ℝ => E'.F '' flatStrip w) hw').symm.trans hE'
    have h := image_eq_of_overlapping_strip_lifts hc D D hEc hEc'
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun _ hz => hπ _ (hw.symm ▸ hz)) (fun _ hz => hπ' _ (hw'.symm ▸ hz)) rfl
      ⟨y, hCI.symm ▸ hy.1, hCI'.symm ▸ hy'.1⟩
    exact Subtype.ext ((hCI.symm.trans h).trans hCI')
  · intro C
    let L := C.choose
    obtain ⟨E, hw, hℓ, hπ, hE⟩ :=
      D.exists_closed_lift_of_horizontalCore hcov hG hh L.degree_pos L.simple hβ L.projection
    let S : flatCylinderLiftImages D G :=
      ⟨E.F '' flatStrip E.w, E, L.degree, L.degree_pos, hw, hℓ, hπ, rfl⟩
    exact ⟨S, Subtype.ext ((range_horizontalLoop_eq_image_inter D E hw hπ hh hE hβ).symm.trans C.range_choose)⟩

end Thurston

