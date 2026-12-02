module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Sphere-valued holomorphic maps read as meromorphic scalar functions -/

open Set Function Topology
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

/-- Reading a holomorphic sphere-valued map in the affine coordinate
gives a meromorphic scalar function. At a point sent to infinity, its
germ is the reciprocal of the holomorphic inverted coordinate. -/
theorem meromorphicAt_affineChart_comp_of_mdifferentiable
    {F : ℂ → OnePoint ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (z : ℂ) :
    MeromorphicAt (OnePoint.affineChart ∘ F) z := by
  by_cases hz : F z = OnePoint.infty
  · let V := F ⁻¹' (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source
    have hV : IsOpen V := OnePoint.invChart.open_source.preimage hF.continuous
    have hzV : z ∈ V := by
      change F z ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source
      rw [hz]
      simp
    have hdiff : DifferentiableOn ℂ (OnePoint.invChart ∘ F) V := by
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      apply mdifferentiableAt_iff_differentiableAt.1
      have ha : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈ atlas ℂ (OnePoint ℂ) := by
        rw [← OnePoint.chartAt_infty]
        exact chart_mem_atlas _ _
      exact (mdifferentiableAt_atlas ha hw).comp w (hF w)
    have hM := ((DifferentiableOn.analyticOnNhd hdiff hV) z hzV).meromorphicAt.inv
    have heq : (fun w => (OnePoint.invChart (F w))⁻¹) = OnePoint.affineChart ∘ F := by
      funext w
      change (OnePoint.invChart (F w))⁻¹ = OnePoint.affineChart (F w)
      induction F w using OnePoint.rec <;> simp
    change MeromorphicAt (fun w => (OnePoint.invChart (F w))⁻¹) z at hM
    rw [heq] at hM
    exact hM
  · let V := {w | F w ≠ OnePoint.infty}
    have hV : IsOpen V := isClosed_singleton.isOpen_compl.preimage hF.continuous
    have hd : DifferentiableOn ℂ (OnePoint.affineChart ∘ F) V := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1
        ((OnePoint.mdifferentiableAt_iff_of_ne_infty hw).1 (hF w)).2).differentiableWithinAt
    exact (DifferentiableOn.analyticOnNhd hd hV z hz).meromorphicAt

end Thurston
