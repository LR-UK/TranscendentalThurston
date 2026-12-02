module

public import Thurston.Teichmuller.ReplaceQCMarkings
public import Thurston.Teichmuller.RealisationUniqueness

@[expose] public section

/-! # Carrying biholomorphic conjugacy across topological markings -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S} {g : ℕ}

/-- The marking replacement keeps the holomorphic maps, so conjugacy
of the quasiconformal realisations gives conjugacy of the original
topological realisations on their full domains. -/
theorem exists_biholomorphic_conjugacy_of_topological_one_puncture_realisations_of_approximations
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) {k : ℕ}
    (hstrict : StrictlyDecreasesDist ((pullbackM hg hex h)^[k]))
    {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (R₁ R₂ : TopologicalHolomorphicRealisation f (A : Set S))
    (hApprox₁ : ∃ u : S ≃ₜ R₁.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (A : Set S) (u.trans R₁.markTarget.symm))
    (hApprox₂ : ∃ u : S ≃ₜ R₂.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (A : Set S) (u.trans R₂.markTarget.symm)) :
    ∃ c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      (∀ x, R₂.markSource.symm (c x) ∈ (f.source : Set S) ↔
        R₁.markSource.symm x ∈ (f.source : Set S)) ∧
      (∀ x, R₁.markSource.symm x ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c x))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm x)))) := by
  have hRep (R : TopologicalHolomorphicRealisation f (A : Set S))
      (hApprox : ∃ u : S ≃ₜ R.carrier, IsQuasiconformal u ∧
        IsotopicToIdRel (A : Set S) (u.trans R.markTarget.symm)) :
      ∃ (u v : S ≃ₜ R.carrier),
        IsQuasiconformal u ∧ IsQuasiconformal v ∧
        IsotopicToIdRel (A : Set S) (v.trans u.symm) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ f.totalize ∘ v.symm) (v '' (f.source : Set S)) ∧
        IsConformalAEOn v (f.source : Set S)ᶜ ∧
        (∀ x, v.symm x ∈ (f.source : Set S) ↔ R.markSource.symm x ∈ (f.source : Set S)) ∧
        ∀ x, v.symm x ∈ (f.source : Set S) →
          u (f.totalize (v.symm x)) = R.markTarget (f.totalize (R.markSource.symm x)) := by
    obtain ⟨u, hu, hIso⟩ := hApprox
    obtain ⟨v, hv, hi, -, hV, hEq⟩ :=
      R.exists_quasiconformal_replacement_markings h hsource hdiscrete u hu hIso
    have hm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ f.totalize ∘ v.symm) (v '' (f.source : Set S)) :=
      R.holomorphic.congr_mono hEq (le_of_eq hV)
    obtain ⟨K, hK⟩ := hv
    have hc : IsConformalAEOn v (f.source : Set S)ᶜ := by
      rw [hsource, compl_compl]
      exact hK.conformalAEOn_countable (countable_singleton e)
    refine ⟨u, v, hu, ⟨K, hK⟩, hi, hm, hc, fun x => ?_, fun x hx => ?_⟩
    · have he (a : S ≃ₜ R.carrier) :
          x ∈ a '' (f.source : Set S) ↔ a.symm x ∈ (f.source : Set S) := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa only [a.symm_apply_apply] using hy
        · intro hx
          exact ⟨a.symm x, hx, a.apply_symm_apply x⟩
      have he' : x ∈ v '' (f.source : Set S) ↔ x ∈ R.markSource '' (f.source : Set S) := by
        rw [hV]
      exact (he v).symm.trans (he'.trans (he R.markSource))
    · exact hEq ⟨v.symm x, hx, v.apply_symm_apply x⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, hi₁, hm₁, hc₁, hD₁, hmap₁⟩ := hRep R₁ hApprox₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hi₂, hm₂, hc₂, hD₂, hmap₂⟩ := hRep R₂ hApprox₂
  let Q₁ : HolomorphicRealisation f (A : Set S) := ⟨R₁.carrier, u₁, v₁, hu₁, hv₁, hi₁, hm₁, hc₁⟩
  let Q₂ : HolomorphicRealisation f (A : Set S) := ⟨R₂.carrier, u₂, v₂, hu₂, hv₂, hi₂, hm₂, hc₂⟩
  obtain ⟨c, ⟨-, hDom, hConj⟩, -⟩ :=
    existsUnique_marked_biholomorphism_of_strict_pullback_iterate hg hex h hstrict Q₁ Q₂
  refine ⟨c, fun x => (hD₂ (c x)).symm.trans ((hDom x).trans (hD₁ x)), ?_⟩
  intro x hx
  have hx' := (hD₁ x).2 hx
  have hy' := (hDom x).2 hx'
  exact (hmap₂ (c x) hy').symm.trans ((hConj x hx').trans (congrArg c (hmap₁ x hx')))

/-- Specialize to a common supply of quasiconformal marking approximations. -/
theorem exists_biholomorphic_conjugacy_of_topological_one_puncture_realisations
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) {k : ℕ}
    (hstrict : StrictlyDecreasesDist ((pullbackM hg hex h)^[k]))
    {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (R₁ R₂ : TopologicalHolomorphicRealisation f (A : Set S))
    (hApprox : ∀ R : TopologicalHolomorphicRealisation f (A : Set S), ∃ u : S ≃ₜ R.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (A : Set S) (u.trans R.markTarget.symm)) :
    ∃ c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      (∀ x, R₂.markSource.symm (c x) ∈ (f.source : Set S) ↔
        R₁.markSource.symm x ∈ (f.source : Set S)) ∧
      (∀ x, R₁.markSource.symm x ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c x))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm x)))) :=
  exists_biholomorphic_conjugacy_of_topological_one_puncture_realisations_of_approximations hg hex h hstrict hsource hdiscrete R₁ R₂
    (hApprox R₁) (hApprox R₂)

end Thurston.TeichM
