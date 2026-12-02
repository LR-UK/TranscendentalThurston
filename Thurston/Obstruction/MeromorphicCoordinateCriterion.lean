module

public import Thurston.Teichmuller.MarkedMeromorphicRealisation
public import Thurston.Obstruction.TopologicalConnectedCriterion
public import Thurston.Teichmuller.RegularComponents

@[expose] public section

/-! # The meromorphic theorem in isotopic quasiregular coordinates -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical

noncomputable section
namespace Thurston

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {f : LocalMap S} {g : LocalMap T} {A : Finset S} {B : Finset T}

/-- A meromorphic realisation is unchanged as a plane function when two
isotopic coordinate changes are made in the original marked map. -/
theorem IsMarkedMeromorphicRealisation.mapCoordinates
    {a : S} {F : ℂ → OnePoint ℂ} (hF : IsMarkedMeromorphicRealisation f (A : Set S) a F)
    (hsource : (f.source : Set S) = {a}ᶜ)
    (α β : S ≃ₜ T) (hB : (B : Set T) = β '' (A : Set S))
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x ∈ (f.source : Set S), g.totalize (β x) = α (f.totalize x)) :
    IsMarkedMeromorphicRealisation g (B : Set T) (β a) F := by
  obtain ⟨hF, a₀, b₀, hIso₀, hb₀, hEq⟩ := hF
  have hIso' : IsotopicToIdRel (B : Set T) ((β.symm.trans b₀).trans (α.symm.trans a₀).symm) := by
    rw [hB]
    refine ((hIso₀.trans hIso).conj β).congr fun z => ?_
    change β (β.symm (α (a₀.symm (b₀ (β.symm z))))) = α (a₀.symm (b₀ (β.symm z)))
    rw [β.apply_symm_apply]
  refine ⟨hF, α.symm.trans a₀, β.symm.trans b₀, hIso', ?_, fun z => ?_⟩
  · change b₀ (β.symm (β a)) = OnePoint.infty
    rwa [β.symm_apply_apply]
  · let x := b₀.symm (z : OnePoint ℂ)
    have hx : x ∈ (f.source : Set S) := by
      rw [hsource, mem_compl_iff, mem_singleton_iff]
      intro he
      exact OnePoint.coe_ne_infty z ((b₀.apply_symm_apply _).symm.trans ((congrArg b₀ he).trans hb₀))
    change F z = a₀ (α.symm (g.totalize (β x)))
    rw [hmap x hx, α.symm_apply_apply]
    exact hEq z

/-- Both directions of independent coordinate changes identify the same
meromorphic functions representing the two marked maps. -/
theorem isMarkedMeromorphicRealisation_iff_of_isotopic_coordinates
    {a : S} {F : ℂ → OnePoint ℂ}
    (hsource : (f.source : Set S) = {a}ᶜ) (α β : S ≃ₜ T)
    (hsource' : (g.source : Set T) = {β a}ᶜ) (hB : (B : Set T) = β '' (A : Set S))
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x ∈ (f.source : Set S), g.totalize (β x) = α (f.totalize x)) :
    IsMarkedMeromorphicRealisation f (A : Set S) a F ↔
      IsMarkedMeromorphicRealisation g (B : Set T) (β a) F := by
  have hback : (A : Set S) = β.symm '' (B : Set T) := by
    rw [hB, image_image]
    simp only [β.symm_apply_apply, image_id']
  have hIso' : IsotopicToIdRel (B : Set T) (α.symm.trans β) := by
    rw [hB]
    refine (hIso.symm.conj β).congr fun x => ?_
    change β (α.symm (β (β.symm x))) = β (α.symm x)
    rw [β.apply_symm_apply]
  have hdom' (x : T) : β.symm x ∈ f.source ↔ x ∈ g.source := by
    have h := (hdom (β.symm x)).symm
    rwa [β.apply_symm_apply] at h
  have hmap' (x : T) (hx : x ∈ g.source) : f.totalize (β.symm x) = α.symm (g.totalize x) := by
    have h := hmap (β.symm x) ((hdom' x).2 hx)
    rw [β.apply_symm_apply] at h
    exact (α.symm_apply_eq.2 h).symm
  refine ⟨fun h => h.mapCoordinates hsource α β hB hIso hdom hmap, fun h => ?_⟩
  have he := h.mapCoordinates hsource' α.symm β.symm hback hIso' hdom' hmap'
  rwa [β.symm_apply_apply] at he


/-- The meromorphic existence and affine uniqueness deduction once the
connected existence criterion has been proved for an isotopic
quasiregular representative. -/
theorem meromorphic_thurston_of_connected_criterion
    [T2Space S] [ChartedSpace ℂ S]
    [T2Space T] [ConnectedSpace T] [CompactSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ω T]
    {a : S} (hsource : (f.source : Set S) = {a}ᶜ) (α β : S ≃ₜ T)
    (hsource' : (g.source : Set T) = {β a}ᶜ)
    (hα : B = A.image α) (hβ : B = A.image β)
    (hIso : IsotopicToIdRel (A : Set S) (α.trans β.symm))
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x ∈ (f.source : Set S), g.totalize (β x) = α (f.totalize x))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcov : IsCoveringMap (f.regularIterateMap (A : Set S) 1))
    (hg : HasGenus T 0) (hex : ¬ IsExceptionalType 0 B.card 0)
    (h : PullbackHyp (B : Set T) g)
    {x₀ y : T} (hy : y ∉ (B : Set T))
    (hinf : {x | x ∈ connectedComponentIn (regDomain g (B : Set T)) x₀ ∧ g.totalize x = y}.Infinite)
    (hdiscrete : ∀ x : g.source, ∀ᶠ y in 𝓝[≠] x, g.map y ≠ g.map x)
    (hApprox : ∀ R : TopologicalHolomorphicRealisation g (B : Set T), ∃ u : T ≃ₜ R.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel (B : Set T) (u.trans R.markTarget.symm))
    (hMain : Nonempty (HolomorphicRealisation g (B : Set T)) ↔ ¬ HasThurstonObstruction h.forward) :
    ((∃ F, IsMarkedMeromorphicRealisation f (A : Set S) a F) ↔ ¬ HasThurstonObstruction hA) ∧
      ∀ F₁ F₂, IsMarkedMeromorphicRealisation f (A : Set S) a F₁ →
        IsMarkedMeromorphicRealisation f (A : Set S) a F₂ →
        ∃ (J : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (u v : ℂ),
          u ≠ 0 ∧ J OnePoint.infty = OnePoint.infty ∧
          (∀ z : ℂ, J z = ((u * z + v : ℂ) : OnePoint ℂ)) ∧
          ∀ z : ℂ, F₂ (u * z + v) = J (F₁ z) := by
  have hB : (B : Set T) = β '' (A : Set S) := by rw [hβ, Finset.coe_image]
  have hm (x : f.source) :
      g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x) := by
    have he := hmap x x.2
    rwa [g.totalize_eq ((hdom x).2 x.2), f.totalize_eq x.2] at he
  have hcov' := g.isCoveringMap_regularIterateMap B.finite_toSet h.continuous h.singularValues h.forward 1
  have hOb := hasThurstonObstruction_iff_of_isotopic_coordinate_change α β hα hβ hIso hdom hm
    hA h.forward hcov hcov'
  have hF (F : ℂ → OnePoint ℂ) :=
    isMarkedMeromorphicRealisation_iff_of_isotopic_coordinates (F := F) hsource α β hsource'
      hB hIso hdom hmap
  have hStrict : StrictlyDecreasesDist (TeichM.pullbackM hg hex h) := by
    letI : LocallyConnectedSpace T := ChartedSpace.locallyConnectedSpace ℂ T
    have hBc := B.finite_toSet.isClosed
    exact TeichM.strictlyDecreasesDist_pullback hg hex h
      (isOpen_regDomain h.continuous hBc).connectedComponentIn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (hasInfiniteSheets_of_infinite_fibre
        g h.continuous hBc h.singularValues hy hinf)
  refine ⟨⟨?_, ?_⟩, fun F₁ F₂ hF₁ hF₂ => ?_⟩
  · rintro ⟨F, hMer⟩ hOrd
    obtain ⟨R, -, -, -⟩ := ((hF F).1 hMer).exists_topological_model hsource'
    have hReal := (nonempty_topologicalHolomorphicRealisation_iff_quasiconformal_of_approximation
      h hsource' hdiscrete hApprox).1 ⟨R⟩
    exact hMain.1 hReal (hOb.1 hOrd)
  · intro hNo
    obtain ⟨R⟩ := hMain.2 (fun hOrd => hNo (hOb.2 hOrd))
    obtain ⟨F, hMer⟩ := R.exists_isMarkedMeromorphicRealisation hg hsource'
    exact ⟨F, (hF F).2 hMer⟩
  · obtain ⟨R₁, e₁, he₁, hF₁Eq⟩ := ((hF F₁).1 hF₁).exists_topological_model hsource'
    obtain ⟨R₂, e₂, he₂, hF₂Eq⟩ := ((hF F₂).1 hF₂).exists_topological_model hsource'
    obtain ⟨J, u, v, hu, hInfJ, hJ, hConj⟩ :=
      TopologicalHolomorphicRealisation.exists_affine_conjugacy_of_one_puncture_realisations
        hg hex h (k := 1) (by simpa only [Function.iterate_one] using hStrict)
        hsource' hdiscrete R₁ R₂ hApprox e₁ e₂ he₁ he₂
    exact ⟨J, u, v, hu, hInfJ, hJ, fun z => by simpa only [hF₁Eq, hF₂Eq] using hConj z⟩
end Thurston
