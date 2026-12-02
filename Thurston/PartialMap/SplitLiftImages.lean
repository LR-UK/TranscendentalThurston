module

public import Thurston.PartialMap.IterateLiftRestriction
public import Thurston.PartialMap.ClosedLiftImageFactor

@[expose] public section

/-! # Split the regular iterate lift without changing its degree or ambient class -/

open Set Function SurfaceDynamics

noncomputable section

namespace Thurston

/-- Composing with a continuous map preserves unoriented free homotopy. -/
theorem UnorientedHomotopic.comp_target {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {α β : C(Circle, E)} (h : UnorientedHomotopic α β) (J : C(E, X)) :
    UnorientedHomotopic (J.comp α) (J.comp β) := by
  rcases h with h | h
  · exact Or.inl ((ContinuousMap.Homotopic.refl J).comp h)
  · exact Or.inr ((ContinuousMap.Homotopic.refl J).comp h)

namespace ClosedCircleLiftImage

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p q : E → X} {β : C(Circle, X)}

/-- Equal covering projections give the same data for each distinct lift image. -/
theorem exists_equiv_of_projection_eq (h : p = q) :
    ∃ e : ClosedCircleLiftImage p β ≃ ClosedCircleLiftImage q β,
      ∀ C, (e C).1 = C.1 ∧ (e C).choose.loop = C.choose.loop ∧
        (e C).choose.degree = C.choose.degree := by
  subst q
  exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩

end ClosedCircleLiftImage

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Set S}
  (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ)
  {β : C(Circle, (Aᶜ : Set S))}

local notation "p" k => f.regularIterateMap A k
local notation "pstep" => f.regularIterateStep A m n
local notation "ι" k => regularDomainInclusion hA k

/-- Splitting a closed lift image of a regular iterate gives its intermediate image
and the lift of the intermediate loop through the shorter covering. The product of
their degrees is the original degree. -/
theorem exists_equiv_joinRegularImages (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A) (hβ : Injective β) :
    ∃ e : (Σ C : ClosedCircleLiftImage (p n) β, ClosedCircleLiftImage (p m)
      ((ι n).comp C.choose.loop)) ≃ ClosedCircleLiftImage (p (m + n)) β,
      ∀ C, (e C).choose.degree = C.2.choose.degree * C.1.choose.degree ∧
        ((ι m).comp C.2.choose.loop).Homotopic ((ι (m + n)).comp (e C).choose.loop) := by
  have hstep : IsCoveringMap pstep := f.isCoveringMap_regularIterateStep hAfin hf hsing hA m n
  have hn : IsCoveringMap (p n) := f.isCoveringMap_regularIterateMap hAfin hf hsing hA n
  have hm : IsCoveringMap (p m) := f.isCoveringMap_regularIterateMap hAfin hf hsing hA m
  have hn' : IsCoveringMap (p (m + n)) := f.isCoveringMap_regularIterateMap hAfin hf hsing hA (m + n)
  have heq := f.regularIterateMap_add A m n
  have hcomp : IsCoveringMap ((p n) ∘ pstep) := heq ▸ hn'
  obtain ⟨P, hP⟩ := ClosedCircleLiftImage.exists_equiv_of_projection_eq (β := β) heq.symm
  let E₁ := Equiv.sigmaCongrRight (fun C : ClosedCircleLiftImage (p n) β =>
    (ClosedCircleLiftImage.equivOfRegularStep hA m n (β := C.choose.loop)).symm)
  let E₂ := Equiv.ofBijective ClosedCircleLiftImage.joinImages
    (ClosedCircleLiftImage.bijective_joinImages hn hstep hcomp hβ)
  refine ⟨E₁.trans (E₂.trans P), fun C => ?_⟩
  let D := E₁ C
  let K := E₂ D
  have hD : ClosedCircleLiftImage.equivOfRegularStep hA m n D.2 = C.2 :=
    (ClosedCircleLiftImage.equivOfRegularStep hA m n).apply_symm_apply _
  have hh := ClosedCircleLiftImage.degree_homotopic_equivOfRegularStep hA m n hm C.1.choose.simple D.2
  change (ClosedCircleLiftImage.equivOfRegularStep hA m n D.2).choose.degree = D.2.choose.degree ∧
    ((ι (m + n)).comp D.2.choose.loop).Homotopic
      ((ι m).comp (ClosedCircleLiftImage.equivOfRegularStep hA m n D.2).choose.loop) at hh
  rw [hD] at hh
  have hKdegree := ClosedCircleLiftImage.degree_joinImages hcomp hβ D
  have hKr : range K.choose.loop = range (D.1.choose.comp β D.2.choose).loop :=
    K.range_choose.trans D.2.range_choose.symm
  have hKloop := ClosedCircleLift.homotopic_of_range_eq hcomp hβ hKr
  change (P K).choose.degree = C.2.choose.degree * C.1.choose.degree ∧
    ((ι m).comp C.2.choose.loop).Homotopic ((ι (m + n)).comp (P K).choose.loop)
  refine ⟨?_, ?_⟩
  · rw [(hP K).2.2, show K.choose.degree = D.2.choose.degree * D.1.choose.degree from hKdegree,
      ← hh.1]
    rfl
  · rw [(hP K).2.1]
    exact hh.2.symm.trans ((ContinuousMap.Homotopic.refl (ι (m + n))).comp hKloop)

end Thurston
