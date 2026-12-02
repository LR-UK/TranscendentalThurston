module

public import Thurston.Obstruction.TotalSphereModel
public import Thurston.Obstruction.FinitePullbackRayCriterion
public import Thurston.Teichmuller.RealisationUniqueness

@[expose] public section

/-! # Realisation and marked uniqueness on the finite-degree sphere -/

open Set Function SurfaceDynamics LiZhongQC TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- In the marked sphere case, the four-mark and pole arguments
supply the strict iterate in the realisation criterion. The two ray
extractions and the weighted converse are the remaining inputs. -/
theorem nonempty_holomorphicRealisation_iff_no_obstruction_of_total_sphere
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hfull : (f.source : Set S) = univ)
    (hvalues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e)
    {M Q : Type*} [TopologicalSpace M] [FirstCountableTopology M]
    [TopologicalSpace Q] [CompactSpace Q] [FirstCountableTopology Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) M Q o)
    (HasCylinder : Q → Prop)
    (hCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      HasCylinder q → HasThurstonObstruction h.forward)
    (hNoCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      ¬ HasCylinder q → HasThurstonObstruction h.forward)
    (hConverse : HasThurstonObstruction h.forward →
      ∃ q B, 0 ≤ B ∧ F.IsObstruction (pullbackM hg hex h) q B) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward := by
  obtain ⟨k, -, hk⟩ :=
    exists_strictlyDecreasing_pullback_iterate_of_total_sphere
      hg hex h hfull hvalues hni e hlocal hbranch horb
  exact nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_strict_iterate
    hg hex h hk F HasCylinder hCylinder hNoCylinder hConverse

/-- Marked biholomorphic uniqueness in finite degree follows from the
strict iterate, independently of the ray extraction results. -/
theorem existsUnique_marked_biholomorphism_of_total_sphere_realisations
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hfull : (f.source : Set S) = univ)
    (hvalues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e)
    (R₁ R₂ : HolomorphicRealisation f (A : Set S)) :
    ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
      (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
        R₁.markSource.symm u ∈ (f.source : Set S)) ∧
      ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  obtain ⟨k, -, hk⟩ :=
    exists_strictlyDecreasing_pullback_iterate_of_total_sphere
      hg hex h hfull hvalues hni e hlocal hbranch horb
  exact existsUnique_marked_biholomorphism_of_strict_pullback_iterate hg hex h hk R₁ R₂

end Thurston.TeichM
