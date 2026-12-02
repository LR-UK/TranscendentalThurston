module

public import Thurston.Levy.PlacedCapCoreInterior
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # A finite regular cover of the actual placed interior -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- Restrict the limiting finite covering to the open core and
identify its target with the placed interior in the original
punctured surface. -/
theorem exists_finite_cover_over_placed_core_interior
    {B X Y E : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [TopologicalSpace E]
    {K L : Set B} (hKL : K ⊆ interior L) (J : C(L, X)) (hJ : Injective J)
    {P : Set X} (hP : ∀ x : L, J x ∈ Pᶜ)
    {p : Y → B} (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
    {q : E → (Pᶜ : Set X)}
    (F : C(p ⁻¹' interior K, E))
    (hF : ∀ z : (p ⁻¹' interior K), (q (F z) : X) =
      J ⟨p z, interior_subset (hKL (interior_subset z.2))⟩) :
    let C := J '' ((Subtype.val : L → B) ⁻¹' K)
    let V := (Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior C
    ∃ p' : (p ⁻¹' interior K) → V, IsCoveringMap p' ∧
      (∀ y, (p' ⁻¹' {y}).Finite) ∧ q ∘ F = Subtype.val ∘ p' := by
  intro C V
  obtain ⟨H, hH⟩ := exists_placed_core_interior_homeomorph hKL J hJ hP
  let U := interior K
  let p₀ := U.restrictPreimage p
  let p' := H ∘ p₀
  refine ⟨p', (hp.restrictPreimage U).homeomorph_comp H, ?_, ?_⟩
  · intro y
    have h := (hFin ((H.symm y : U) : B)).preimage
      (f := (Subtype.val : (p ⁻¹' U) → Y)) Subtype.val_injective.injOn
    refine h.subset fun z hz => ?_
    have he : H (p₀ z) = y := hz
    exact congrArg (Subtype.val : U → B) (H.injective (he.trans (H.apply_symm_apply y).symm))
  · funext z
    apply Subtype.ext
    exact (hF z).trans (hH (p₀ z)).symm

end Thurston

