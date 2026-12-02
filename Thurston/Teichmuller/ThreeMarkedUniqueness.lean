module

public import Thurston.Teichmuller.ThreeMarkedSphere
public import Thurston.Teichmuller.RealisationUniqueness

@[expose] public section

/-! # Uniqueness of the realisation on a three-marked sphere -/

open Set SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace Thurston.TeichM

universe u

/-- Any two holomorphic realisations on a three-marked sphere are
conjugate on their full domains by a unique marked biholomorphism. -/
theorem existsUnique_marked_biholomorphism_of_realisations_three_marks
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
    (hg : HasGenus S 0) (hA : A.card = 3) {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    (R₁ R₂ : HolomorphicRealisation f (A : Set S)) :
    ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
      (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
        R₁.markSource.symm u ∈ (f.source : Set S)) ∧
      ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  apply existsUnique_marked_biholomorphism_of_equivalent_targets h R₁ R₂
  let m₁ : MarkedStructure S := ⟨R₁.carrier, R₁.markTarget, R₁.markTarget_qc⟩
  let m₂ : MarkedStructure S := ⟨R₂.carrier, R₂.markTarget, R₂.markTarget_qc⟩
  have hs := subsingleton_teich_of_genus_zero_three_marks hg hA
  exact Quotient.exact (hs.elim
    (Quotient.mk (MarkedStructure.setoid S (A : Set S)) m₁)
    (Quotient.mk (MarkedStructure.setoid S (A : Set S)) m₂))

end Thurston.TeichM
