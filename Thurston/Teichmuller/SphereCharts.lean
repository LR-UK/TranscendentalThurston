module

public import RiemannDynamics.Uniformization.SphereManifold
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

@[expose] public section

/-! # The two libraries' charted structures on the Riemann sphere agree -/

open Set OnePoint Topology
noncomputable section

namespace Thurston

/-- The affine charts in the two sphere libraries are the same
partial homeomorphism. -/
theorem sphereChartFinite_eq_affineChart :
    RiemannDynamics.sphereChartFinite = (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) := by
  rw [RiemannDynamics.sphereChartFinite_eq_canonical]
  apply OpenPartialHomeomorph.ext
  · intro x
    change OnePoint.toComplex x = OnePoint.affineChart x
    induction x using OnePoint.rec with
    | infty => rw [OnePoint.affineChart_infty]; rfl
    | coe z => rw [OnePoint.affineChart_coe]; rfl
  · intro z
    rw [OpenPartialHomeomorph.symm_symm, OnePoint.affineChart_symm_apply]
    with_unfolding_all rfl
  · rw [OpenPartialHomeomorph.symm_source, OnePoint.affineChart_source]
    with_unfolding_all rfl

/-- The inverted charts in the two sphere libraries are the same
partial homeomorphism. -/
theorem sphereChartInfty_eq_invChart :
    RiemannDynamics.sphereChartInfty = (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) := by
  rw [RiemannDynamics.sphereChartInfty_eq_canonical]
  apply OpenPartialHomeomorph.ext
  · intro x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      by_cases hz : z = 0
      · subst z
        show RiemannSphere.invCoeOpenPartialHomeomorph.symm ((0 : ℂ) : OnePoint ℂ) =
          OnePoint.invChart ((0 : ℂ) : OnePoint ℂ)
        rw [OnePoint.invChart_coe]
        simp [RiemannSphere.coe_zero]
      · simp [RiemannSphere.inv_coe hz]
  · intro z
    rw [OpenPartialHomeomorph.symm_symm, RiemannSphere.invCoeOpenPartialHomeomorph_apply]
    by_cases hz : z = 0
    · subst z
      simp [RiemannSphere.coe_zero]
    · simp [RiemannSphere.inv_coe hz, OnePoint.invChart_symm_of_ne_zero hz]
  · rw [OpenPartialHomeomorph.symm_source, OnePoint.invChart_source]
    apply Set.ext
    intro z
    have ht : RiemannSphere.coeOpenPartialHomeomorph.target = {OnePoint.infty}ᶜ := by
      with_unfolding_all rfl
    simp [RiemannSphere.invCoeOpenPartialHomeomorph, OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialEquiv.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      RiemannSphere.invHomeomorph_symm, RiemannSphere.invHomeomorph_apply, ht]

/-- Uniformisation in the donor's sphere atlas and the Tau Ceti
classification of sphere automorphisms use identical charted structures. -/
theorem chartedSpaceSphere_eq_onePoint :
    RiemannDynamics.chartedSpaceSphere = (OnePoint.instChartedSpace : ChartedSpace ℂ (OnePoint ℂ)) := by
  apply ChartedSpace.ext
  · apply Set.ext
    intro e
    change (e = RiemannDynamics.sphereChartFinite ∨ e = RiemannDynamics.sphereChartInfty) ↔
      e ∈ ({OnePoint.affineChart, OnePoint.invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ))
    simp [sphereChartFinite_eq_affineChart, sphereChartInfty_eq_invChart]
  · funext x
    induction x using OnePoint.rec with
    | infty => exact sphereChartInfty_eq_invChart
    | coe _ => exact sphereChartFinite_eq_affineChart

end Thurston
