module

public import Thurston.Obstruction.MarkedCoordinateSquare
public import Thurston.Obstruction.ConnectedThurstonCriterion

@[expose] public section

/-! # Invariance of the ordinary obstruction under an isotopic change of markings -/

open Set Function SurfaceDynamics
open scoped Manifold ContDiff Classical

universe u

namespace Thurston

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]
  {A : Finset S} {B : Finset T} {f : LocalMap S} {g : LocalMap T}

/-- A stable obstruction remains a stable obstruction under the
left-right coordinate change used in the meromorphic corollary. -/
theorem hasThurstonObstruction_of_isotopic_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hB : ∀ x : g.source, (x : T) ∈ B → g.map x ∈ B)
    (hcov : IsCoveringMap (g.regularIterateMap (B : Set T) 1)) :
    HasThurstonObstruction hA → HasThurstonObstruction hB := by
  rintro ⟨ι, F, d, c, hstable, hfinite, hρ⟩
  letI : Fintype ι := F
  letI : DecidableEq ι := d
  let c' (i : ι) := (c i).mapMarkedHomeomorph α hα
  have hm : thurstonMatrixExtended hB c' = thurstonMatrixExtended hA c :=
    thurstonMatrixExtended_eq_of_isotopic_coordinate_change α β hα hβ hIso hdom hmap hA hB hcov c
  refine ⟨ι, F, d, c', hstable.map_isotopic_coordinate_change α β hα hβ hIso hdom hmap hA hB hcov,
    ?_, ?_⟩
  · rw [hm]
    exact hfinite
  · unfold thurstonMatrix at hρ ⊢
    rw [hm]
    exact hρ

/-- Obstructions are equivalent under the changes of coordinates
in the topological meromorphic theorem. -/
theorem hasThurstonObstruction_iff_of_isotopic_coordinate_change
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hB : ∀ x : g.source, (x : T) ∈ B → g.map x ∈ B)
    (hcovF : IsCoveringMap (f.regularIterateMap (A : Set S) 1))
    (hcovG : IsCoveringMap (g.regularIterateMap (B : Set T) 1)) :
    HasThurstonObstruction hA ↔ HasThurstonObstruction hB := by
  refine ⟨hasThurstonObstruction_of_isotopic_coordinate_change α β hα hβ hIso hdom hmap hA hB hcovG,
    ?_⟩
  have hα' : A = B.image α.symm := by rw [hα, Finset.image_image]; simp
  have hβ' : A = B.image β.symm := by rw [hβ, Finset.image_image]; simp
  have hIso' : IsotopicToIdRel (B : Set T) (α.symm.trans β) := by
    have h := hIso.symm.conj α
    rw [hα, Finset.coe_image]
    exact h.congr fun x => α.apply_symm_apply (β (α.symm x))
  have hdom' (y : T) : β.symm y ∈ f.source ↔ y ∈ g.source := by
    have h := (hdom (β.symm y)).symm
    rwa [β.apply_symm_apply] at h
  have hmap' (y : g.source) : f.map ⟨β.symm (y : T), (hdom' y).2 y.2⟩ = α.symm (g.map y) := by
    let x : f.source := ⟨β.symm (y : T), (hdom' y).2 y.2⟩
    have hy : (⟨β (x : S), (hdom x).2 x.2⟩ : g.source) = y :=
      Subtype.ext (β.apply_symm_apply y)
    have he := hmap x
    rw [hy] at he
    exact α.symm_apply_eq.2 he |>.symm
  exact hasThurstonObstruction_of_isotopic_coordinate_change α.symm β.symm hα' hβ' hIso'
    hdom' hmap' hB hA hcovF

end Thurston
