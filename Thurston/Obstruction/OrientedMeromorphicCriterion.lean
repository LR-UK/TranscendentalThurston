module

public import Thurston.Teichmuller.OrientedMeromorphicRealisation
public import Thurston.Obstruction.MeromorphicCoordinateCriterion

@[expose] public section

/-! # The oriented meromorphic criterion from the marked connected theorem -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointOrientedMeromorphicCriterion :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {f g : LocalMap Sphere} {A B : Finset Sphere}

/-- Only the models of the given oriented meromorphic functions
need quasiconformal marking approximations. The connected criterion
then gives existence and affine uniqueness in the original coordinates. -/
theorem oriented_meromorphic_thurston_of_connected_criterion
    {e : Sphere} (hsource : (f.source : Set Sphere) = {e}ᶜ) (α β : Sphere ≃ₜ Sphere)
    (hαpos : PositiveSphereHomeomorph α) (hβpos : PositiveSphereHomeomorph β)
    (hsource' : (g.source : Set Sphere) = {β e}ᶜ)
    (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set Sphere) (α.trans β.symm))
    (hdom : ∀ x : Sphere, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x ∈ (f.source : Set Sphere), g.totalize (β x) = α (f.totalize x))
    (hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A)
    (hcov : IsCoveringMap (f.regularIterateMap (A : Set Sphere) 1))
    (hg : HasGenus Sphere 0) (hex : ¬ IsExceptionalType 0 B.card 0)
    (h : PullbackHyp (B : Set Sphere) g)
    {x₀ y : Sphere} (hy : y ∉ (B : Set Sphere))
    (hinf : {x | x ∈ connectedComponentIn (regDomain g (B : Set Sphere)) x₀ ∧ g.totalize x = y}.Infinite)
    (hdiscrete : ∀ x : g.source, ∀ᶠ y in 𝓝[≠] x, g.map y ≠ g.map x)
    (hApprox : ∀ a : Sphere ≃ₜ Sphere, PositiveSphereHomeomorph a → ∃ u : Sphere ≃ₜ Sphere,
      IsQuasiconformal u ∧ IsotopicToIdRel (B : Set Sphere) (u.trans a.symm))
    (hPosQC : ∀ u : Sphere ≃ₜ Sphere, IsQuasiconformal u → PositiveSphereHomeomorph u)
    (hMain : Nonempty (HolomorphicRealisation g (B : Set Sphere)) ↔ ¬ HasThurstonObstruction h.forward) :
    ((∃ F, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F) ↔ ¬ HasThurstonObstruction hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₂ →
        ∃ (J : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere) (u v : ℂ),
          u ≠ 0 ∧ J OnePoint.infty = OnePoint.infty ∧
          (∀ z : ℂ, J z = ((u * z + v : ℂ) : Sphere)) ∧
          ∀ z : ℂ, F₂ (u * z + v) = J (F₁ z) := by
  have hB : (B : Set Sphere) = β '' (A : Set Sphere) := by rw [hβ, Finset.coe_image]
  have hm (x : f.source) :
      g.map ⟨β (x : Sphere), (hdom x).2 x.2⟩ = α (f.map x) := by
    have he := hmap x x.2
    rwa [g.totalize_eq ((hdom x).2 x.2), f.totalize_eq x.2] at he
  have hcov' := g.isCoveringMap_regularIterateMap B.finite_toSet h.continuous h.singularValues h.forward 1
  have hOb := hasThurstonObstruction_iff_of_isotopic_coordinate_change α β hα hβ hIso hdom hm
    hA h.forward hcov hcov'
  have hF (F : ℂ → Sphere) :=
    isOrientedMarkedMeromorphicRealisation_iff_of_coordinates (F := F) hsource α β hαpos hβpos
      hsource' hB hIso hdom hmap
  have hStrict : StrictlyDecreasesDist (TeichM.pullbackM hg hex h) := by
    letI : LocallyConnectedSpace Sphere := ChartedSpace.locallyConnectedSpace ℂ Sphere
    have hBc := B.finite_toSet.isClosed
    exact TeichM.strictlyDecreasesDist_pullback hg hex h
      (isOpen_regDomain h.continuous hBc).connectedComponentIn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (hasInfiniteSheets_of_infinite_fibre
        g h.continuous hBc h.singularValues hy hinf)
  refine ⟨⟨?_, ?_⟩, fun F₁ F₂ hF₁ hF₂ => ?_⟩
  · rintro ⟨F, hMer⟩ hOrd
    obtain ⟨R, -, -, -, ⟨u, hu, hU⟩⟩ := ((hF F).1 hMer).exists_approximable_model hsource' hApprox
    obtain ⟨v, hv, hiso, -, hV, hEq⟩ :=
      R.exists_quasiconformal_replacement_markings h hsource' hdiscrete u hu hU
    have hHolo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ g.totalize ∘ v.symm) (v '' (g.source : Set Sphere)) :=
      R.holomorphic.congr_mono hEq (le_of_eq hV)
    obtain ⟨K, hK⟩ := hv
    have hAE : IsConformalAEOn v (g.source : Set Sphere)ᶜ := by
      rw [hsource', compl_compl]
      exact hK.conformalAEOn_countable (countable_singleton _)
    exact hMain.1 ⟨⟨R.carrier, u, v, hu, ⟨K, hK⟩, hiso, hHolo, hAE⟩⟩ (hOb.1 hOrd)
  · intro hNo
    obtain ⟨R⟩ := hMain.2 (fun hOrd => hNo (hOb.2 hOrd))
    obtain ⟨F, hMer⟩ := R.exists_oriented_meromorphic_realisation hg hsource' hPosQC
    exact ⟨F, (hF F).2 hMer⟩
  · obtain ⟨R₁, e₁, he₁, hF₁Eq, hA₁⟩ := ((hF F₁).1 hF₁).exists_approximable_model hsource' hApprox
    obtain ⟨R₂, e₂, he₂, hF₂Eq, hA₂⟩ := ((hF F₂).1 hF₂).exists_approximable_model hsource' hApprox
    obtain ⟨J, u, v, hu, hInfJ, hJ, hConj⟩ :=
      TopologicalHolomorphicRealisation.exists_affine_conjugacy_of_one_puncture_realisations_of_approximations
        hg hex h (k := 1) (by simpa only [Function.iterate_one] using hStrict)
        hsource' hdiscrete R₁ R₂ hA₁ hA₂ e₁ e₂ he₁ he₂
    exact ⟨J, u, v, hu, hInfJ, hJ, fun z => by simpa only [hF₁Eq, hF₂Eq] using hConj z⟩

end Thurston
