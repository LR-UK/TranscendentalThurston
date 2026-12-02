module

public import Thurston.PartialMap.CoordinateRepresentative
public import Thurston.Teichmuller.MarkedMeromorphicRealisation

@[expose] public section

/-! # The parabolic factorization in sphere coordinates -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicCoordinates : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {S : Type*} [TopologicalSpace S] {f : LocalMap S} {e : S}

/-- The parabolic factorization makes the partial map holomorphic
in independent source and target coordinates. -/
theorem coordinateRepresentative_holomorphic_of_parabolic_expression
    (hsource : (f.source : Set S) = {e}ᶜ)
    (φ ψ : S ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (heq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z))) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f.coordinateRepresentative φ ψ).totalize
      ((f.coordinateRepresentative φ ψ).source : Set Sphere) := by
  let g := f.coordinateRepresentative φ ψ
  have hg : (g.source : Set Sphere) = {OnePoint.infty}ᶜ :=
    (f.coordinateRepresentative_source_eq_compl_singleton φ ψ hsource).trans (by rw [hψ])
  have hEq : EqOn (H ∘ OnePoint.affineChart) g.totalize (g.source : Set Sphere) := by
    intro p hp
    have hp' : p ≠ OnePoint.infty := by simpa [hg] using hp
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp'
    rw [f.coordinateRepresentative_totalize φ ψ hp]
    simpa only [Function.comp_apply, OnePoint.affineChart_coe] using heq z
  refine MDifferentiableOn.congr ?_ (fun _ hx => (hEq hx).symm)
  intro p hp
  have ha : (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ) ∈ atlas ℂ Sphere := by
    rw [← OnePoint.chartAt_coe (0 : ℂ)]
    exact chart_mem_atlas _ _
  have hp' : p ∈ (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ).source := by
    rwa [OnePoint.affineChart_source, ← hg]
  exact ((hH _).comp p (mdifferentiableAt_atlas ha hp')).mdifferentiableWithinAt

/-- The smooth target replacement agrees pointwise with the source
marking on the labelled points, and is in its relative isotopy class. -/
theorem parabolic_replacement_isotopic
    {A : Set S} (φ ψ : S ≃ₜ Sphere) (a : Sphere ≃ₜ Sphere)
    (ha : IsotopicToIdRel (φ '' A) (a.trans (φ.symm.trans ψ).symm)) :
    IsotopicToIdRel A ((φ.trans a).trans ψ.symm) ∧ EqOn (φ.trans a) ψ A := by
  have hconj := ha.conj φ.symm
  have himage : φ.symm '' (φ '' A) = A := by
    rw [image_image]
    simp only [φ.symm_apply_apply, image_id']
  rw [himage] at hconj
  have hi : IsotopicToIdRel A ((φ.trans a).trans ψ.symm) := by
    refine hconj.congr fun x => ?_
    change φ.symm (φ (ψ.symm (a (φ x)))) = ψ.symm (a (φ x))
    rw [φ.symm_apply_apply]
  refine ⟨hi, ?_⟩
  obtain ⟨I, hI, hEnd⟩ := hi
  intro x hx
  apply ψ.symm.injective
  rw [ψ.symm_apply_apply]
  change ((φ.trans a).trans ψ.symm) x = x
  rw [← hEnd, I.final_apply]
  exact hI 1 x hx

end Thurston
