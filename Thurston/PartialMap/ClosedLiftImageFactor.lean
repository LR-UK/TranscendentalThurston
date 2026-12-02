module

public import Thurston.PartialMap.CircleLiftFactor

@[expose] public section

/-! # The bijection between images of composite lifts and images of two-step lifts -/

open Set Function Topology

noncomputable section

namespace Thurston.ClosedCircleLiftImage

variable {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  {p : E → Y} {q : Y → X} {β : C(Circle, X)}

/-- A finite closed lift maps onto its target image. -/
theorem image_range_eq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {g : Z → W} {δ : C(Circle, W)} (L : ClosedCircleLift g δ) :
    g '' range L.loop = range δ := by
  rw [← range_comp, show g ∘ L.loop = δ ∘ circlePower (L.degree : ℤ) from funext L.projection,
    range_comp, (ClosedCircleLift.circlePower_surjective L.degree_pos).range_eq, image_univ]

/-- Join the two distinct closed-lift images along the chosen parametrisation of
the intermediate loop. -/
def joinImages (a : Σ C : ClosedCircleLiftImage q β, ClosedCircleLiftImage p C.choose.loop) :
    ClosedCircleLiftImage (q ∘ p) β :=
  ⟨a.2.1, a.1.choose.comp β a.2.choose, a.2.range_choose⟩

theorem image_joinImages (a : Σ C : ClosedCircleLiftImage q β, ClosedCircleLiftImage p C.choose.loop) :
    p '' (joinImages a).1 = a.1.1 := by
  change p '' a.2.1 = a.1.1
  rw [← a.2.range_choose, image_range_eq, a.1.range_choose]

/-- A composite lift image is counted once, even when several lifts have the same
free homotopy class. Its upper and intermediate images recover the two-step choice. -/
theorem bijective_joinImages (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (hc : IsCoveringMap (q ∘ p)) (hβ : Injective β) :
    Bijective (joinImages (p := p) (q := q) (β := β)) := by
  constructor
  · rintro ⟨C, D⟩ ⟨C', D'⟩ h
    have he : C = C' := Subtype.ext ((image_joinImages ⟨C, D⟩).symm.trans
      ((congrArg (fun t : ClosedCircleLiftImage (q ∘ p) β => p '' t.1) h).trans
        (image_joinImages ⟨C', D'⟩)))
    subst C'
    have hd : D = D' := Subtype.ext (congrArg (fun t : ClosedCircleLiftImage (q ∘ p) β => t.1) h)
    rw [hd]
  · intro L
    obtain ⟨M, N, hN, -⟩ := ClosedCircleLift.exists_factor hp hq hc hβ L.choose
    let C : ClosedCircleLiftImage q β := ⟨range M.loop, M, rfl⟩
    obtain ⟨K, hK, -⟩ := ClosedCircleLift.exists_over_same_target_image hq hβ
      C.range_choose.symm N
    refine ⟨⟨C, ⟨range K.loop, K, rfl⟩⟩, Subtype.ext ?_⟩
    change range K.loop = L.1
    rw [hK, hN, L.range_choose]

/-- Degrees of the lift images multiply under the two-step bijection. -/
theorem degree_joinImages (hc : IsCoveringMap (q ∘ p)) (hβ : Injective β)
    (a : Σ C : ClosedCircleLiftImage q β, ClosedCircleLiftImage p C.choose.loop) :
    (joinImages a).choose.degree = a.2.choose.degree * a.1.choose.degree := by
  have he : range (joinImages a).choose.loop = range (a.1.choose.comp β a.2.choose).loop :=
    (joinImages a).range_choose.trans a.2.range_choose.symm
  exact ClosedCircleLift.degree_eq_of_range_eq hc hβ he

end Thurston.ClosedCircleLiftImage

