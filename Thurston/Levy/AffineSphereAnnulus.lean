module

public import Thurston.Topology.SerialBridge
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

@[expose] public section

/-! # Round annuli in the affine sphere coordinate -/

open Set Topology LiZhongQC
open scoped Manifold

noncomputable section
namespace Thurston

local instance affineSphereAnnulusChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- The round annulus translated by `p` in the affine sphere coordinate. -/
def affineSphereAnnulus (p : ℂ) (r R : ℝ) (hr : 0 < r) (h : r < R) :
    ConfAnnulus (OnePoint ℂ) where
  r₁ := r
  r₂ := R
  pos := hr
  lt := h
  e z := OnePoint.some (z + p)
  inj := fun x _ y _ he => add_right_cancel (OnePoint.coe_injective he)
  holo := fun z _ => (OnePoint.mdifferentiableAt_coe_comp_iff).2
    (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.add_const p))

end Thurston

