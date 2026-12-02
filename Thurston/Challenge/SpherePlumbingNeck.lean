module

public import Thurston.Challenge.ClassicalInputs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Thurston.Levy.SphereMobiusPlumbing
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

@[expose] public section

/-! # Plumbing necks in normalized sphere coordinates -/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S}

local instance spherePlumbingNeckSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- A translated sphere coordinate realizes the round plumbing annulus
once the nonzero parameter is small enough. -/
def PlumbingNeck.ofSphereCoordinates
    (E : ∀ n, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (p t : ℕ → ℂ) (hT : Tendsto t atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hne : ∀ n, t n ≠ 0) (hsmall : ∀ n, ‖t n‖ < c * c) :
    PlumbingNeck P X where
  cutoff := c
  cutoff_pos := hc
  parameter := t
  pinches := hT
  annulus n :=
    { innerRadius := ‖t n‖ / c
      outerRadius := c
      inner_pos := div_pos (norm_pos_iff.2 (hne n)) hc
      radii_lt := (div_lt_iff₀ hc).2 (hsmall n)
      embedding := fun z => E n ((p n + z : ℂ) : OnePoint ℂ)
      injective := fun _ _ _ _ h => add_left_cancel (OnePoint.coe_injective ((E n).injective h))
      holomorphic := by
        apply MDifferentiable.mdifferentiableOn
        exact ((E n).contMDiff.mdifferentiable (by simp)).comp
          ((OnePoint.contMDiff_coe.mdifferentiable (by simp)).comp
            (((differentiable_const (p n)).add differentiable_id).mdifferentiable)) }
  inner_radius _ := rfl
  outer_radius _ := rfl

end TranscendentalThurston
