module

public import Thurston.Cylinder.CylinderCoreBijection
public import Thurston.Cylinder.CylinderOpenCover
public import Thurston.PartialMap.MarkedLiftTransport

@[expose] public section

/-! # Counting marked cores among the finite flat cylinder lifts -/

open Set Function Complex Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y}

/-- For a fixed maximal cylinder, the bijection with closed core lifts preserves the
marked core class and weights a lift by the downstairs modulus divided by its degree. -/
theorem exists_equiv_marked_flatCylinderLiftImages_closedCoreLifts
    (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    (hmax : ∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
      E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {β : C(Circle, X)} (hβi : Injective β)
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I))
    {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    let p := fun y : V => G y
    let J : C(V, puncturedOpens A) := ⟨inclusion hV, continuous_inclusion hV⟩
    ∃ e : flatCylinderLiftImages D p ≃ ClosedCircleLiftImage p β,
      ∀ C, ∃ H : LiftedMaximalCylinder q G V,
        H.image = Subtype.val '' C.1 ∧
        UnorientedHomotopic ((H.annulus hV).core) (J.comp (e C).choose.loop) ∧
        (H.annulus hV).mod = ENNReal.ofReal ((D.w / D.ℓ) / (e C).choose.degree) := by
  intro p J
  have hp (y : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y :=
    (hG y y.2).comp y ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  obtain ⟨e, he⟩ := exists_equiv_flatCylinderLiftImages_closedCoreLifts D hcov hp hh hβ
  refine ⟨e, fun C => ?_⟩
  obtain ⟨E, d, hd, hw, hℓ, hπ, hC⟩ := C.2
  let H := D.toAmbient hq hmax hcov hG E d hd hw hℓ hπ
  obtain ⟨a, hai, ha, hat⟩ := E.exists_horizontalLoop (hw.symm ▸ hh)
  have haπ (z : Circle) : p (a z) = β (circlePower (d : ℤ) z) := by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
      ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
    rw [hat, hπ, circlePower_exp, hβ]
    · congr 1
      rw [hℓ]
      push_cast
      ring
    · change ((E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I).im ∈ Ioo 0 E.w
      simpa [Complex.add_im, Complex.mul_im, hw] using hh
  let L : ClosedCircleLift p β := ⟨a, hai, d, hd, haπ⟩
  have hR : range (e C).choose.loop = range L.loop := by
    rw [(e C).range_choose, he C]
    change C.1 ∩ p ⁻¹' range β = range a
    rw [← hC]
    exact (range_horizontalLoop_eq_image_inter D E hw hπ hh hat hβ).symm
  have hd' := ClosedCircleLift.degree_eq_of_range_eq hcov hβi hR
  have hclass := ClosedCircleLift.homotopic_of_range_eq hcov hβi hR
  refine ⟨H, ?_, Or.inl ?_, ?_⟩
  · change (Subtype.val ∘ E.F) '' flatStrip E.w = Subtype.val '' C.1
    exact (Set.image_image Subtype.val E.F _).symm.trans
      (congrArg (fun S : Set V => Subtype.val '' S) hC)
  · rw [D.core_toAmbient hq hmax hcov hG E d hd hw hℓ hπ hV]
    exact (ContinuousMap.Homotopic.refl J).comp (ha.symm.trans hclass)
  · rw [H.mod_lift_eq hV]
    change ENNReal.ofReal ((D.w / D.ℓ) / d) = _
    exact congrArg (fun n : ℕ => ENNReal.ofReal ((D.w / D.ℓ) / n)) hd'.symm

end Thurston
