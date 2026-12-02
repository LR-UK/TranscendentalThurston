module

public import Thurston.Levy.LimitingCover
public import Thurston.Teichmuller.PullbackQuadDiff

@[expose] public section

/-! # The preferred coordinates of a limiting cover project to the base coordinates -/

open Set Function TauCeti TauCeti.UniversalCover LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P]
  [SemilocallySimplyConnectedSpace P] [ChartedSpace ℂ P] {p : P} {H : Subgroup (FundamentalGroup P p)}

/-- In the pulled-back atlas, preferred coordinates are the same
as the preferred coordinates of the projected points. -/
theorem chartAt_limitingCover_apply (x y : SubgroupQuotient p H) :
    chartAt ℂ x y = chartAt ℂ (subgroupQuotientProj p H x) (subgroupQuotientProj p H y) :=
  ((isCoveringMap_subgroupQuotientProj p H).isLocalHomeomorph.chartAt_chartedSpaceComap_apply x y)

/-- On the target domain of a limiting-cover chart, its inverse
projects to the inverse of the corresponding base chart. -/
theorem chartAt_limitingCover_symm_project (x : SubgroupQuotient p H) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    subgroupQuotientProj p H ((chartAt ℂ x).symm z) =
      (chartAt ℂ (subgroupQuotientProj p H x)).symm z := by
  let G := subgroupQuotientProj p H
  let e := chartAt ℂ x
  let C := chartAt ℂ (G x)
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have hG : G y ∈ C.source := by
    have hc := (isCoveringMap_subgroupQuotientProj p H).isLocalHomeomorph
    have he := hc.chartAt_chartedSpaceComap (H := ℂ) x
    change y ∈ (chartAt ℂ x).source at hy
    rw [he, OpenPartialHomeomorph.trans_source] at hy
    change G y ∈ C.source
    have hEq : (hc.localInverseAt x).symm y = G y := congrFun (hc.localInverseAt_symm x) y
    rw [← hEq]
    exact hy.2
  have hCoord : C (G y) = z := by
    rw [← chartAt_limitingCover_apply x y]
    exact e.right_inv hz
  change G y = C.symm z
  rw [← hCoord, C.left_inv hG]

/-- The holomorphic transition between two limiting-cover charts
is the corresponding base transition on their overlap. -/
theorem chartTransition_limitingCover_eq_base (x y : SubgroupQuotient p H) {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) :
    chartTransition x y z = chartTransition (subgroupQuotientProj p H x) (subgroupQuotientProj p H y) z := by
  unfold chartTransition
  rw [chartAt_limitingCover_apply, chartAt_limitingCover_symm_project y hz]

end Thurston