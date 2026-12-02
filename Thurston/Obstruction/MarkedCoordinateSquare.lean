module

public import Thurston.Obstruction.LeftRightGeometricLifts
public import Thurston.Teichmuller.Isotopy

@[expose] public section

/-! # The regular-cover square of a marked coordinate change -/

open Set Function SurfaceDynamics LiZhongQC TauCeti
open scoped Classical unitInterval

noncomputable section

namespace Thurston

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]
  {A : Finset S} {B : Finset T} {f : LocalMap S} {g : LocalMap T}

/-- Trace the relative isotopy on the complement of the marks.
The two coordinate changes give the same free homotopy classes. -/
theorem homotopic_puncturedHomeomorphs_of_isotopy
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (γ : C(Circle, puncturedOpens A)) :
    ((puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp γ).Homotopic
      ((puncturedHomeomorph α hα : C(puncturedOpens A, puncturedOpens B)).comp γ) := by
  obtain ⟨Φ, hΦ, hEnd⟩ := hIso
  let H (p : unitInterval × Circle) := Φ.toContinuousMap (p.1, (γ p.2 : S))
  have hc : Continuous H :=
    Φ.toContinuousMap.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp γ.continuous).comp continuous_snd))
  have hm (p : unitInterval × Circle) : β (H p) ∈ puncturedOpens B := by
    change β (H p) ∉ B
    rw [hβ, β.injective.mem_finset_image]
    exact apply_not_mem_of_fixes hΦ p.1 (γ p.2).2
  let C : C(unitInterval × Circle, puncturedOpens B) :=
    ⟨fun p => ⟨β (H p), hm p⟩, (β.continuous.comp hc).subtype_mk _⟩
  refine ⟨⟨C, fun z => ?_, fun z => ?_⟩⟩
  · apply Subtype.ext
    exact congrArg β (Φ.map_zero_left (γ z : S))
  · apply Subtype.ext
    change β (Φ.toContinuousMap (1, (γ z : S))) = α (γ z : S)
    rw [← Φ.final_apply, hEnd]
    exact β.apply_symm_apply _

/-- Left-right coordinates identify the regular one-step domains.
Both the actual source and the unmarked endpoint condition are preserved. -/
def regularOneStepHomeomorph_of_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α)
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x)) :
    f.regularIterateDomain (A : Set S) 1 ≃ₜ g.regularIterateDomain (B : Set T) 1 :=
  β.subtype fun x => by
    change (x ∈ f.iterateDomain 1 ∧ f.totalize^[1] x ∉ A) ↔
      (β x ∈ g.iterateDomain 1 ∧ g.totalize^[1] (β x) ∉ B)
    rw [f.iterateDomain_one, g.iterateDomain_one, Function.iterate_one, Function.iterate_one]
    have hval (hx : x ∈ f.source) :
        g.totalize (β x) = α (f.totalize x) := by
      rw [g.totalize_eq ((hdom x).2 hx), f.totalize_eq hx]
      exact hmap ⟨x, hx⟩
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨(hdom x).2 hx, ?_⟩
      rw [hval hx, hα, α.injective.mem_finset_image]
      exact hx'
    · rintro ⟨hx, hx'⟩
      have hx₀ := (hdom x).1 hx
      refine ⟨hx₀, ?_⟩
      rwa [hval hx₀, hα, α.injective.mem_finset_image] at hx'

/-- The regular maps intertwine under the source-domain and target
coordinate changes. -/
theorem regularIterateMap_one_comp_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α)
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x)) :
    g.regularIterateMap (B : Set T) 1 ∘ regularOneStepHomeomorph_of_coordinate_change α β hα hdom hmap =
      puncturedHomeomorph α hα ∘ f.regularIterateMap (A : Set S) 1 := by
  funext x
  apply Subtype.ext
  change g.totalize^[1] (β (x : S)) = α (f.totalize^[1] (x : S))
  have hx : (x : S) ∈ f.source := by
    have hx' : (x : S) ∈ f.iterateDomain 1 := x.2.1
    rwa [f.iterateDomain_one] at hx'
  rw [Function.iterate_one, Function.iterate_one, g.totalize_eq ((hdom x).2 hx), f.totalize_eq hx]
  exact hmap ⟨x, hx⟩

/-- The actual left-right equivalence preserves matrix entries;
relative isotopy supplies the common correspondence of marked classes. -/
theorem thurstonMatrixExtended_eq_of_isotopic_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hB : ∀ x : g.source, (x : T) ∈ B → g.map x ∈ B)
    (hcov : IsCoveringMap (g.regularIterateMap (B : Set T) 1))
    {ι : Type*} (c : ι → CurveRep A) :
    thurstonMatrixExtended hB (fun i => (c i).mapMarkedHomeomorph α hα) =
      thurstonMatrixExtended hA c := by
  let H := regularOneStepHomeomorph_of_coordinate_change α β hα hdom hmap
  apply thurstonMatrixExtended_eq_of_leftRight_homeomorph hA hB α β hα hβ H
    (regularIterateMap_one_comp_coordinate_change α β hα hdom hmap) _ _ hcov
  · apply ContinuousMap.ext
    intro x
    exact Subtype.ext (rfl : β (x : S) = β (x : S))
  · intro a
    exact Or.inl (homotopic_puncturedHomeomorphs_of_isotopy α β hα hβ hIso a.loop)

/-- The relative isotopy identifies the marked classes that enter the
stability condition, as well as their intersection numbers. -/
theorem IsStableCurveFamily.map_isotopic_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hB : ∀ x : g.source, (x : T) ∈ B → g.map x ∈ B)
    (hcov : IsCoveringMap (g.regularIterateMap (B : Set T) 1))
    {ι : Type*} {c : ι → CurveRep A} (hc : IsStableCurveFamily hA c) :
    IsStableCurveFamily hB (fun i => (c i).mapMarkedHomeomorph α hα) := by
  let H := regularOneStepHomeomorph_of_coordinate_change α β hα hdom hmap
  apply IsStableCurveFamily.map_leftRight_homeomorph hA hB α β hα hβ H
    (regularIterateMap_one_comp_coordinate_change α β hα hdom hmap) _ _ hcov hc
  · apply ContinuousMap.ext
    intro x
    exact Subtype.ext (rfl : β (x : S) = β (x : S))
  · intro a
    exact Or.inl (homotopic_puncturedHomeomorphs_of_isotopy α β hα hβ hIso a.loop)

end Thurston
