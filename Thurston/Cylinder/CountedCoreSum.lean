module

public import Thurston.Cylinder.CountedCoreImage
public import Thurston.Cylinder.CylinderRebase

@[expose] public section

/-! # The counted cylinder series as a sum over the downstairs cylinders and their closed lifts -/

open Set Function TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y}

/-- A simple closed lift assigned to its ambient punctured free homotopy class. -/
def closedCoreLiftsInClass {A : Finset Y}
    (hV : (V : Set Y) ⊆ puncturedOpens A)
    (α : C(Circle, puncturedOpens A)) (β : C(Circle, X)) :=
  {L : ClosedCircleLiftImage (fun y : V => G y) β //
    UnorientedHomotopic ((⟨inclusion hV, continuous_inclusion hV⟩ :
      C(V, puncturedOpens A)).comp L.choose.loop) α}

/-- Counting lifted maximal cylinders by their open images is exactly counting
the closed components of their base cores, with each term carrying its geometric weight. -/
theorem exists_equiv_countedCylinderImages_closedCores
    (hq : IsHolQuadDiff q) (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A)
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π) (α : CurveRep A)
    {ι : Type*} (D : ι → FlatCylChart q)
    (hmax : ∀ j, ∀ E : FlatCylChart q, (D j).F '' flatStrip (D j).w ⊆ E.F '' flatStrip E.w →
      E.F '' flatStrip E.w ⊆ (D j).F '' flatStrip (D j).w)
    (hDinj : Injective (fun j => (D j).F '' flatStrip (D j).w))
    (hDsur : ∀ E : FlatCylChart q,
      (∀ E' : FlatCylChart q, E.F '' flatStrip E.w ⊆ E'.F '' flatStrip E'.w →
        E'.F '' flatStrip E'.w ⊆ E.F '' flatStrip E.w) →
      ∃ j, (D j).F '' flatStrip (D j).w = E.F '' flatStrip E.w)
    (h : ι → ℝ) (hh : ∀ j, h j ∈ Ioo 0 (D j).w)
    (β : ι → C(Circle, X)) (hβi : ∀ j, Injective (β j)) (hβe : ∀ j, IsEssentialLoop (β j))
    (hβ : ∀ j (t : ℝ), β j (Circle.exp (2 * Real.pi * t)) =
      (D j).F (((D j).ℓ : ℂ) * (t : ℂ) + ((h j : ℝ) : ℂ) * Complex.I)) :
    ∃ e : (Σ j, closedCoreLiftsInClass (G := G) hV α.loop (β j)) ≃
      countedCylinderImages q G V hV α.loop,
      ∀ L, ((countedCylinder (e L)).annulus hV).mod =
        ENNReal.ofReal (((D L.1).w / (D L.1).ℓ) / L.2.1.choose.degree) := by
  classical
  let p := fun y : V => G y
  let J : C(V, puncturedOpens A) := ⟨inclusion hV, continuous_inclusion hV⟩
  have hp (y : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y :=
    (hG y y.2).comp y ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  choose e he using fun j => exists_equiv_marked_flatCylinderLiftImages_closedCoreLifts
    hq (D j) (hmax j) hcov hG (hh j) (hβi j) (hβ j) hV
  let H j (C : flatCylinderLiftImages (D j) p) := (he j C).choose
  have hH j (C : flatCylinderLiftImages (D j) p) :
      (H j C).image = Subtype.val '' C.1 ∧
      UnorientedHomotopic ((H j C).annulus hV).core (J.comp (e j C).choose.loop) ∧
      ((H j C).annulus hV).mod =
        ENNReal.ofReal (((D j).w / (D j).ℓ) / (e j C).choose.degree) :=
    (he j C).choose_spec
  have hx j (C : flatCylinderLiftImages (D j) p) :
      G '' (H j C).image = (D j).F '' flatStrip (D j).w := by
    obtain ⟨E, d, hd, hw, hℓ, hπ', hC⟩ := C.2
    rw [(hH j C).1, ← hC]
    calc
      G '' (Subtype.val '' (E.F '' flatStrip E.w)) = (p ∘ E.F) '' flatStrip E.w := by
        rw [image_image, image_image]
        rfl
      _ = (D j).F '' flatStrip (D j).w := by
        rw [(show EqOn (p ∘ E.F) (D j).F (flatStrip E.w) from hπ').image_eq, hw]
  let F : (Σ j, closedCoreLiftsInClass (G := G) hV α.loop (β j)) →
      countedCylinderImages q G V hV α.loop := fun L =>
    let C := (e L.1).symm L.2.1
    ⟨(H L.1 C).image, H L.1 C, rfl, by
      change UnorientedHomotopic ((H L.1 C).annulus hV).core α.loop
      exact (hH L.1 C).2.1.trans (by dsimp [C]; rw [(e L.1).apply_symm_apply]; exact L.2.2)⟩
  have hb : Bijective F := by
    constructor
    · rintro ⟨i, L⟩ ⟨j, M⟩ hLM
      have heq : (H i ((e i).symm L.1)).image = (H j ((e j).symm M.1)).image :=
        congrArg Subtype.val hLM
      have hij := hDinj ((hx i _).symm.trans ((congrArg (fun S : Set Y => G '' S) heq).trans (hx j _)))
      subst j
      rw [(hH i _).1, (hH i _).1] at heq
      have hC : (e i).symm L.1 = (e i).symm M.1 :=
        Subtype.ext (Subtype.val_injective.image_injective heq)
      exact congrArg (Sigma.mk i) (Subtype.ext ((e i).symm.injective hC))
    · intro W
      let K := countedCylinder W
      obtain ⟨j, hj⟩ := hDsur K.base K.maximal
      let E := K.toCover hcov hG
      have hπ' (z : ℂ) (hz : z ∈ flatStrip E.w) : p (E.F z) = K.base.F z :=
        (congrArg G (K.val_toCover hcov hG hz)).trans (K.proj z hz)
      obtain ⟨Et, d, hd, hw, hℓ, hproj, himg⟩ :=
        exists_rebased_closed_cylinder_lift (D j) K.base hcov hp E K.degree_pos
          K.width K.circumference hπ' hj (hh j) (hβi j) (hβe j) (hβ j)
      let C : flatCylinderLiftImages (D j) p :=
        ⟨Et.F '' flatStrip Et.w, Et, d, hd, hw, hℓ, hproj, rfl⟩
      have hamb : (H j C).image = K.image := by
        rw [(hH j C).1]
        change Subtype.val '' (Et.F '' flatStrip Et.w) = _
        rw [himg, image_image]
        exact (show EqOn (Subtype.val ∘ E.F) K.lift.F (flatStrip K.lift.w) from
          fun _ hz => K.val_toCover hcov hG hz).image_eq
      have hcore := (LiftedMaximalCylinder.hasCore_iff_of_image_eq (hV := hV) hπ hamb α).2
        (countedCylinder_core W)
      have hL : UnorientedHomotopic (J.comp (e j C).choose.loop) α.loop :=
        (hH j C).2.1.symm.trans hcore
      let L : closedCoreLiftsInClass (G := G) hV α.loop (β j) := ⟨e j C, hL⟩
      refine ⟨⟨j, L⟩, Subtype.ext ?_⟩
      change (H j ((e j).symm (e j C))).image = W.1
      rw [(e j).symm_apply_apply, hamb]
      exact countedCylinder_image W
  refine ⟨Equiv.ofBijective F hb, fun L => ?_⟩
  let C := (e L.1).symm L.2.1
  have heq : (countedCylinder (F L)).image = (H L.1 C).image :=
    countedCylinder_image (F L)
  change ((countedCylinder (F L)).annulus hV).mod = _
  rw [LiftedMaximalCylinder.mod_eq_of_image_eq (hV := hV) heq, (hH L.1 C).2.2]
  dsimp [C]
  rw [(e L.1).apply_symm_apply]

end Thurston
