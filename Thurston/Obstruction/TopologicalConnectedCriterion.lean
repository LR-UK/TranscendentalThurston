module

public import Thurston.Obstruction.MarkedObstructionTransport
public import Thurston.Teichmuller.ReplaceQCMarkings

@[expose] public section

/-! # The topological criterion after choosing meromorphic coordinates -/

open Set Function Filter Topology SurfaceDynamics
open scoped Manifold ContDiff Classical

universe u

namespace Thurston

/-- Relative topological realisations are transported in both directions
by the isotopic source and target coordinate changes. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_of_coordinate_change
    {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {f : LocalMap S} {g : LocalMap T} {A : Set S} {B : Set T}
    (α β : S ≃ₜ T) (hB : B = β '' A)
    (hIso : IsotopicToIdRel A (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x)) :
    Nonempty (TopologicalHolomorphicRealisation f A) ↔
      Nonempty (TopologicalHolomorphicRealisation g B) := by
  have hback : β.symm '' B = A := by
    rw [hB, image_image]
    simp only [β.symm_apply_apply, image_id']
  have hIso' : IsotopicToIdRel B (α.symm.trans β) := by
    rw [hB]
    apply (hIso.symm.conj β).congr
    intro x
    change β (α.symm (β (β.symm x))) = β (α.symm x)
    rw [β.apply_symm_apply]
  have hdom' (y : T) : β.symm y ∈ f.source ↔ y ∈ g.source := by
    have h := (hdom (β.symm y)).symm
    rwa [β.apply_symm_apply] at h
  have hmap' (y : g.source) : f.map ⟨β.symm (y : T), (hdom' y).2 y.2⟩ = α.symm (g.map y) := by
    let x : f.source := ⟨β.symm (y : T), (hdom' y).2 y.2⟩
    have hy : (⟨β (x : S), (hdom x).2 x.2⟩ : g.source) = y :=
      Subtype.ext (β.apply_symm_apply y)
    have he := hmap x
    rw [hy] at he
    exact (α.symm_apply_eq.2 he).symm
  constructor
  · rintro ⟨R⟩
    have R' : TopologicalHolomorphicRealisation f (β.symm '' B) :=
      Eq.mp (congrArg (TopologicalHolomorphicRealisation f) hback.symm) R
    exact ⟨R'.pullCoordinates α.symm β.symm hIso' hdom' hmap'⟩
  · rintro ⟨R⟩
    have R' : TopologicalHolomorphicRealisation g (β '' A) :=
      Eq.mp (congrArg (TopologicalHolomorphicRealisation g) hB) R
    exact ⟨R'.pullCoordinates α β hIso hdom hmap⟩

/-- Once a quasiregular representative and smooth marking approximation
are available, the connected criterion gives the topological criterion
for the original one-puncture map. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_no_obstruction_of_coordinates
    {S T : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ω T]
    {f : LocalMap S} {g : LocalMap T} {A : Finset S} {B : Finset T}
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcov : IsCoveringMap (f.regularIterateMap (A : Set S) 1))
    (h : PullbackHyp (B : Set T) g) {e : T} (hsource : (g.source : Set T) = {e}ᶜ)
    (hdiscrete : ∀ x : g.source, ∀ᶠ y in 𝓝[≠] x, g.map y ≠ g.map x)
    (hApprox : ∀ R : TopologicalHolomorphicRealisation g (B : Set T), ∃ u : T ≃ₜ R.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (B : Set T) (u.trans R.markTarget.symm))
    (hCriterion : Nonempty (HolomorphicRealisation g (B : Set T)) ↔
      ¬ HasThurstonObstruction h.forward) :
    Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction hA := by
  have hmark : (B : Set T) = β '' (A : Set S) := by rw [hβ, Finset.coe_image]
  have hcov' := g.isCoveringMap_regularIterateMap B.finite_toSet h.continuous h.singularValues h.forward 1
  calc
    _ ↔ Nonempty (TopologicalHolomorphicRealisation g (B : Set T)) :=
      nonempty_topologicalHolomorphicRealisation_iff_of_coordinate_change α β hmark hIso hdom hmap
    _ ↔ Nonempty (HolomorphicRealisation g (B : Set T)) :=
      nonempty_topologicalHolomorphicRealisation_iff_quasiconformal_of_approximation
        h hsource hdiscrete hApprox
    _ ↔ ¬ HasThurstonObstruction h.forward := hCriterion
    _ ↔ _ := not_congr (hasThurstonObstruction_iff_of_isotopic_coordinate_change
      α β hα hβ hIso hdom hmap hA h.forward hcov hcov').symm

end Thurston
