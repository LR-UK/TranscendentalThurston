module

public import Thurston.Levy.PlacedCapBoundaryOrientation

@[expose] public section

/-! # The placed interior as an open subset of the original punctured surface -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- The interior of the reference core has the same marking as the
interior of the compact placed core, including its puncture restriction. -/
theorem exists_placed_core_interior_homeomorph
    {B X : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace X] [ChartedSpace ℂ X]
    {K L : Set B} (hKL : K ⊆ interior L) (J : C(L, X)) (hJ : Injective J)
    {P : Set X} (hP : ∀ x : L, J x ∈ Pᶜ) :
    let C := J '' ((Subtype.val : L → B) ⁻¹' K)
    let V := (Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior C
    ∃ H : interior K ≃ₜ V,
      ∀ y : interior K, ((H y : (Pᶜ : Set X)) : X) =
        J ⟨y, interior_subset (hKL (interior_subset y.2))⟩ := by
  intro C V
  let F (y : interior K) := J ⟨y, interior_subset (hKL (interior_subset y.2))⟩
  have hF : IsOpenEmbedding F :=
    isOpenEmbedding_compactPlacement_restrict isOpen_interior (interior_subset.trans (hKL.trans interior_subset)) J hJ
  have hRange : range F = interior C := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (mem_interior_placed_core_iff hKL J hJ ⟨z, hKL (interior_subset z.2)⟩).2 z.2
    · intro hy
      obtain ⟨z, hz, rfl⟩ := interior_subset hy
      have hz' : (z : B) ∈ interior K := (mem_interior_placed_core_iff hKL J hJ ⟨z, hKL hz⟩).1 hy
      exact ⟨⟨z, hz'⟩, rfl⟩
  let E : interior K ≃ₜ (interior C : Set X) :=
    hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
  have hC : interior C ⊆ Pᶜ := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := interior_subset hy
    exact hP z
  let H₀ : (interior C : Set X) ≃ₜ V :=
    { toFun := fun z => ⟨⟨z, hC z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨E.trans H₀, fun _ => rfl⟩

end Thurston

