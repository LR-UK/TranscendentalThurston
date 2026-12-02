module

public import Thurston.Teichmuller.ParabolicCoordinates

@[expose] public section

/-! # A sphere-valued meromorphic expression with its actual markings -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointSphereRealisationFromCoordinates :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {S : Type} [TopologicalSpace S] {f : LocalMap S} {A : Set S} {e : S}

/-- The cover model retains the chosen sphere markings themselves,
which allows approximation in their individual isotopy classes. -/
def topologicalRealisationOfSphereCoordinates
    (hsource : (f.source : Set S) = {e}ᶜ)
    (α β : S ≃ₜ Sphere) (hβ : β e = OnePoint.infty)
    (hIso : IsotopicToIdRel A (β.trans α.symm))
    {F : ℂ → Sphere} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (heq : ∀ z : ℂ, F z = α (f.totalize (β.symm z))) :
    TopologicalHolomorphicRealisation f A where
  carrier := Sphere
  markTarget := α
  markSource := β
  isotopic := hIso
  holomorphic := by
    let g := f.coordinateRepresentative α β
    have hg := coordinateRepresentative_holomorphic_of_parabolic_expression hsource α β hβ hF heq
    have hdom : (g.source : Set Sphere) = β '' (f.source : Set S) := by
      ext z
      change β.symm z ∈ f.source ↔ z ∈ β '' (f.source : Set S)
      constructor
      · exact fun hz => ⟨β.symm z, hz, β.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        rwa [β.symm_apply_apply]
    have he' : EqOn (α ∘ f.totalize ∘ β.symm) g.totalize (g.source : Set Sphere) :=
      fun z hz => (f.coordinateRepresentative_totalize α β hz).symm
    rw [← hdom]
    exact hg.congr he'

/-- In the canonical sphere coordinate the recovered model is the
given function, at every finite point, including its poles. -/
theorem planeExpression_topologicalRealisationOfSphereCoordinates
    (hsource : (f.source : Set S) = {e}ᶜ)
    (α β : S ≃ₜ Sphere) (hβ : β e = OnePoint.infty)
    (hIso : IsotopicToIdRel A (β.trans α.symm))
    {F : ℂ → Sphere} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (heq : ∀ z : ℂ, F z = α (f.totalize (β.symm z))) :
    (topologicalRealisationOfSphereCoordinates hsource α β hβ hIso hF heq).planeExpression
      (Diffeomorph.refl 𝓘(ℂ) Sphere ω) = F := funext fun z => (heq z).symm

end Thurston
