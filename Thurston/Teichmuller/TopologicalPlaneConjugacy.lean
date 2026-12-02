module

public import Thurston.Teichmuller.TopologicalRealisationConjugacy
public import Thurston.Teichmuller.PlaneRealisation

@[expose] public section

/-! # Affine conjugacy of the topological meromorphic realisations -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TopologicalHolomorphicRealisation

universe u

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S : Type u} [TopologicalSpace S] {f : LocalMap S} {A : Set S}

/-- Read a topological realisation in conformal sphere coordinates. -/
def planeExpression (R : TopologicalHolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (z : ℂ) : OnePoint ℂ :=
  e (R.markTarget (f.totalize (R.markSource.symm (e.symm (z : OnePoint ℂ)))))

private theorem planeExpression_source (R : TopologicalHolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a)
    (hinf : e (R.markSource a) = OnePoint.infty) (z : ℂ) :
    R.markSource.symm (e.symm (z : OnePoint ℂ)) ∈ (f.source : Set S) := by
  apply (hsource _).2
  intro h
  apply OnePoint.coe_ne_infty z
  rw [← hinf, ← h, R.markSource.apply_symm_apply, e.apply_symm_apply]

variable [T2Space S] [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Topological meromorphic realisations of the same marked map are
affinely conjugate once the marking approximation and the strict
pullback are supplied. The conjugacy transports the full sphere-valued
functions, including their poles. -/
theorem exists_affine_conjugacy_of_one_puncture_realisations_of_approximations
    {g : ℕ} {P : Finset S} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g P.card 0)
    (h : PullbackHyp (P : Set S) f) {k : ℕ}
    (hstrict : StrictlyDecreasesDist ((TeichM.pullbackM hg hex h)^[k]))
    {a : S} (hsource : (f.source : Set S) = {a}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (R₁ R₂ : TopologicalHolomorphicRealisation f (P : Set S))
    (hApprox₁ : ∃ u : S ≃ₜ R₁.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (P : Set S) (u.trans R₁.markTarget.symm))
    (hApprox₂ : ∃ u : S ≃ₜ R₂.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (P : Set S) (u.trans R₂.markTarget.symm))
    (e₁ : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (e₂ : R₂.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (h₁inf : e₁ (R₁.markSource a) = OnePoint.infty) (h₂inf : e₂ (R₂.markSource a) = OnePoint.infty) :
    ∃ (C : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (α β : ℂ),
      α ≠ 0 ∧ C OnePoint.infty = OnePoint.infty ∧ (∀ z : ℂ, C z = ((α * z + β : ℂ) : OnePoint ℂ)) ∧
      ∀ z : ℂ, R₂.planeExpression e₂ (α * z + β) = C (R₁.planeExpression e₁ z) := by
  obtain ⟨c, hDom, hConj⟩ :=
    TeichM.exists_biholomorphic_conjugacy_of_topological_one_puncture_realisations_of_approximations
      hg hex h hstrict hsource hdiscrete R₁ R₂ hApprox₁ hApprox₂
  have hsource (x : S) : x ∈ (f.source : Set S) ↔ x ≠ a := by
    simp only [hsource, mem_compl_iff, mem_singleton_iff]
  let C := (e₁.symm.trans c).trans e₂
  have ha : c (R₁.markSource a) = R₂.markSource a := by
    apply R₂.markSource.symm.injective
    rw [R₂.markSource.symm_apply_apply]
    by_contra hn
    have hmem := (hDom (R₁.markSource a)).1 ((hsource _).2 hn)
    rw [R₁.markSource.symm_apply_apply] at hmem
    exact (hsource a).1 hmem rfl
  have hCinf : C OnePoint.infty = OnePoint.infty := by
    change e₂ (c (e₁.symm OnePoint.infty)) = OnePoint.infty
    rw [← h₁inf, e₁.symm_apply_apply, ha]
    exact h₂inf.trans h₁inf.symm
  obtain ⟨α, β, hα, hC⟩ := Diffeomorph.exists_apply_coe_eq_mul_add (n := ω) C (by simp) hCinf
  refine ⟨C, α, β, hα, hCinf, hC, fun z => ?_⟩
  have hu : e₂.symm ((α * z + β : ℂ) : OnePoint ℂ) = c (e₁.symm (z : OnePoint ℂ)) := by
    apply e₂.injective
    change e₂ (e₂.symm ((α * z + β : ℂ) : OnePoint ℂ)) = e₂ (c (e₁.symm (z : OnePoint ℂ)))
    rw [e₂.apply_symm_apply]
    exact (hC z).symm
  change e₂ (R₂.markTarget (f.totalize (R₂.markSource.symm (e₂.symm
    ((α * z + β : ℂ) : OnePoint ℂ))))) = C (R₁.planeExpression e₁ z)
  rw [hu, hConj _ (planeExpression_source R₁ e₁ hsource h₁inf z)]
  simp [C, planeExpression]

/-- The affine comparison with a common source of marking approximations. -/
theorem exists_affine_conjugacy_of_one_puncture_realisations
    {g : ℕ} {P : Finset S} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g P.card 0)
    (h : PullbackHyp (P : Set S) f) {k : ℕ}
    (hstrict : StrictlyDecreasesDist ((TeichM.pullbackM hg hex h)^[k]))
    {a : S} (hsource : (f.source : Set S) = {a}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (R₁ R₂ : TopologicalHolomorphicRealisation f (P : Set S))
    (hApprox : ∀ R : TopologicalHolomorphicRealisation f (P : Set S), ∃ u : S ≃ₜ R.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (P : Set S) (u.trans R.markTarget.symm))
    (e₁ : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (e₂ : R₂.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (h₁inf : e₁ (R₁.markSource a) = OnePoint.infty) (h₂inf : e₂ (R₂.markSource a) = OnePoint.infty) :
    ∃ (C : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (α β : ℂ),
      α ≠ 0 ∧ C OnePoint.infty = OnePoint.infty ∧ (∀ z : ℂ, C z = ((α * z + β : ℂ) : OnePoint ℂ)) ∧
      ∀ z : ℂ, R₂.planeExpression e₂ (α * z + β) = C (R₁.planeExpression e₁ z) := by
  exact exists_affine_conjugacy_of_one_puncture_realisations_of_approximations
    hg hex h hstrict hsource hdiscrete R₁ R₂ (hApprox R₁) (hApprox R₂) e₁ e₂ h₁inf h₂inf

end Thurston.TopologicalHolomorphicRealisation
