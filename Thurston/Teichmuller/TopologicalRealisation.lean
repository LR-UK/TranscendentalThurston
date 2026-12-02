module

public import Thurston.Teichmuller.Realisation

@[expose] public section

/-! # Topological markings for a holomorphic realisation -/

open Set Function SurfaceDynamics
open scoped Manifold ContDiff

universe u

namespace Thurston

/-- A realisation with homeomorphic markings. The two markings are isotopic
relative to the given labels, and the entire realised domain is retained. -/
structure TopologicalHolomorphicRealisation {S : Type u} [TopologicalSpace S]
    (f : LocalMap S) (A : Set S) where
  carrier : Type u
  [instTopologicalSpace : TopologicalSpace carrier]
  [instChartedSpace : ChartedSpace ℂ carrier]
  [instIsManifold : IsManifold 𝓘(ℂ) ω carrier]
  markTarget : S ≃ₜ carrier
  markSource : S ≃ₜ carrier
  isotopic : IsotopicToIdRel A (markSource.trans markTarget.symm)
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (markTarget ∘ f.totalize ∘ markSource.symm)
    (markSource '' (f.source : Set S))

attribute [instance] TopologicalHolomorphicRealisation.instTopologicalSpace
  TopologicalHolomorphicRealisation.instChartedSpace TopologicalHolomorphicRealisation.instIsManifold

/-- Quasiconformal markings supply a topological realisation with the exact
same holomorphic map. -/
def HolomorphicRealisation.toTopological {S : Type u} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] {f : LocalMap S} {A : Set S}
    (R : HolomorphicRealisation f A) : TopologicalHolomorphicRealisation f A :=
  ⟨R.carrier, R.markTarget, R.markSource, R.isotopic, R.holomorphic⟩

/-- Pull the markings of a realisation back across an isotopic left-right
coordinate change. Its holomorphic expression on the realised domain is
unchanged. -/
def TopologicalHolomorphicRealisation.pullCoordinates
    {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {f : LocalMap S} {g : LocalMap T} {A : Set S}
    (α β : S ≃ₜ T)
    (R : TopologicalHolomorphicRealisation g (β '' A))
    (hIso : IsotopicToIdRel A (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x)) :
    TopologicalHolomorphicRealisation f A where
  carrier := R.carrier
  markTarget := α.trans R.markTarget
  markSource := β.trans R.markSource
  isotopic := by
    have h := R.isotopic.conj β.symm
    simp only [image_image, β.symm_apply_apply, image_id'] at h
    exact (h.trans hIso.symm).congr fun x => by
      change α.symm (β (β.symm (R.markTarget.symm (R.markSource (β x))))) =
        α.symm (R.markTarget.symm (R.markSource (β x)))
      rw [β.apply_symm_apply]
  holomorphic := by
    have hU : (β.trans R.markSource) '' (f.source : Set S) =
        R.markSource '' (g.source : Set T) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨β z, (hdom z).2 hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hz' : β (β.symm z) ∈ (g.source : Set T) := by
          rw [β.apply_symm_apply]
          exact hz
        exact ⟨β.symm z, (hdom (β.symm z)).1 hz', congrArg R.markSource (β.apply_symm_apply z)⟩
    rw [hU]
    apply R.holomorphic.congr
    rintro y ⟨z, hz, rfl⟩
    have hz' : β (β.symm z) ∈ (g.source : Set T) := by
      rw [β.apply_symm_apply]
      exact hz
    have hx : β.symm z ∈ f.source := (hdom (β.symm z)).1 hz'
    change R.markTarget (α (f.totalize (β.symm (R.markSource.symm (R.markSource z))))) =
      R.markTarget (g.totalize (R.markSource.symm (R.markSource z)))
    rw [R.markSource.symm_apply_apply, f.totalize_eq hx]
    apply congrArg R.markTarget
    have he : g.totalize (β (β.symm z)) = α (f.map ⟨β.symm z, hx⟩) :=
      (g.totalize_eq ((hdom (β.symm z)).2 hx)).trans (hmap ⟨β.symm z, hx⟩)
    rw [β.apply_symm_apply] at he
    exact he.symm

end Thurston
