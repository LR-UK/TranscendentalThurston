module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Intermediate
public import TauCeti.Geometry.Manifold.Instances.Comap
public import Thurston.Levy.CompatibleSheetLabels
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # The connected Riemann surface covers of a limiting component -/

open Set Function TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P]
  [SemilocallySimplyConnectedSpace P] [ChartedSpace ℂ P]

/-- The limiting cover has the charts pulled back from the punctured component
along the endpoint projection of the universal-cover quotient. -/
scoped instance limitingCoverChartedSpace (p : P) (H : Subgroup (FundamentalGroup P p)) :
    ChartedSpace ℂ (SubgroupQuotient p H) :=
  (isCoveringMap_subgroupQuotientProj p H).isLocalHomeomorph.chartedSpaceComap

/-- Those charts give the limiting cover its complex manifold structure. -/
scoped instance limitingCoverIsManifold [IsManifold 𝓘(ℂ) ω P]
    (p : P) (H : Subgroup (FundamentalGroup P p)) :
    IsManifold 𝓘(ℂ) ω (SubgroupQuotient p H) :=
  (isCoveringMap_subgroupQuotientProj p H).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The limiting projection is holomorphic for the pulled-back atlas. -/
theorem contMDiff_limitingCoverProj (p : P) (H : Subgroup (FundamentalGroup P p)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (subgroupQuotientProj p H) :=
  (isCoveringMap_subgroupQuotientProj p H).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- A nested family of closed-lift subgroups gives compatible pointed
holomorphic coverings of a common punctured component. -/
theorem exists_holomorphic_limitingCover_maps (p : P) {J : Type*} [Preorder J]
    (H : J → Subgroup (FundamentalGroup P p)) (hH : Antitone H) :
    ∃ F : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient p (H j), SubgroupQuotient p (H i)),
      ∀ {i j : J} (h : i ≤ j), IsCoveringMap (F h) ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (F h) ∧
        F h (SubgroupQuotient.basepoint p (H j)) = SubgroupQuotient.basepoint p (H i) ∧
        subgroupQuotientProj p (H i) ∘ F h = subgroupQuotientProj p (H j) := by
  have he (i j : J) (h : i ≤ j) :=
    (exists_isCoveringMap_subgroupQuotientProj_comp_eq_iff_le p (H j) (H i)).2 (hH h)
  choose F hF using he
  refine ⟨fun {i j} h => F i j h, fun {i j} h => ?_⟩
  obtain ⟨hc, hbase, hcomp⟩ := hF i j h
  have hp := (isCoveringMap_subgroupQuotientProj p (H i)).isLocalHomeomorph
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (F i j h) :=
    hp.contMDiff_chartedSpaceComap_iff.2 ⟨(F i j h).continuous, hcomp.symm ▸ contMDiff_limitingCoverProj p (H j)⟩
  exact ⟨hc, hh, hbase, hcomp⟩

end Thurston
