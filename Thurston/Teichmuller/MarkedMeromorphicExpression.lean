module

public import Thurston.Teichmuller.PlaneRealisation
public import Thurston.Teichmuller.ScalarMeromorphic

@[expose] public section

/-! # Marked meromorphic functions from genus-zero realisations -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local instance markedMeromorphicExpressionChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Set S}

/-- A genus-zero realisation with one omitted source point gives
an actual sphere-valued meromorphic function on the plane, with both
markings carried into the same conformal sphere coordinates. -/
theorem HolomorphicRealisation.exists_marked_meromorphic_expression
    (R : HolomorphicRealisation f A) (hg : HasGenus S 0) {a : S}
    (hsource : ∀ x, x ∈ (f.source : Set S) ↔ x ≠ a) :
    ∃ (α β : S ≃ₜ OnePoint ℂ) (F : ℂ → OnePoint ℂ),
      IsotopicToIdRel A (β.trans α.symm) ∧ β a = OnePoint.infty ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ Meromorphic (OnePoint.affineChart ∘ F) ∧
      ∀ x : f.source, F (OnePoint.affineChart (β x)) = α (f.map x) := by
  obtain ⟨e, heInf, he⟩ := R.exists_planeExpression_of_genus_zero hg hsource
  let α := R.markTarget.trans e.toHomeomorph
  let β := R.markSource.trans e.toHomeomorph
  have hIso : IsotopicToIdRel A (β.trans α.symm) := R.isotopic.congr fun x => by
    change R.markTarget.symm (R.markSource x) = R.markTarget.symm (e.symm (e (R.markSource x)))
    rw [e.symm_apply_apply]
  refine ⟨α, β, R.planeExpression e, hIso, heInf, he,
    meromorphicAt_affineChart_comp_of_mdifferentiable he, ?_⟩
  intro x
  have hx : β (x : S) ≠ OnePoint.infty := by
    rw [← show β a = OnePoint.infty from heInf, β.injective.ne_iff]
    exact (hsource x).1 x.2
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hx
  have hE : e (R.markSource x) = (z : OnePoint ℂ) := hz.symm
  have hβz : OnePoint.affineChart (β x) = z := by rw [← hz]; simp
  rw [hβz, HolomorphicRealisation.planeExpression]
  change e (R.markTarget (f.totalize (R.markSource.symm (e.symm (z : OnePoint ℂ))))) =
    e (R.markTarget (f.map x))
  rw [← hE, e.symm_apply_apply, R.markSource.symm_apply_apply, f.totalize_eq x.2]

end Thurston
