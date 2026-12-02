module

public import Thurston.Levy.MeromorphicCoordinateWinding
public import Thurston.Levy.PullbackMeromorphicQuadratic
public import Thurston.Levy.MeromorphicQuadraticQuotient

@[expose] public section

/-! # A quotient of quadratic differentials in a common coordinate -/

open Set Filter Function Topology LiZhongQC Jacobians
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- In any regular coordinate, the scalar quotient is the ratio of
the two pulled-back coefficients. -/
theorem meromorphic_quadratic_quotient_comp_coordinate
    {q p : X → ℂ → ℂ} {F : MeromorphicFunction X}
    (hF : F.toFun = fun x => q x (chartAt ℂ x x) / p x (chartAt ℂ x x))
    {e : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (he : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e w) (hi : InjOn e U)
    {z : ℂ} (hz : z ∈ U) :
    F.toFun (e z) = pbQD q e z z / pbQD p e z z := by
  have hChart (w : ℂ) : chartAt ℂ w = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  have hC : ContinuousOn e U := fun w hw => (he w hw).continuousAt.continuousWithinAt
  have hzD : z ∈ pbDom e U z := by
    simpa [pbDom, hChart] using And.intro hz (mem_chart_source ℂ (e z))
  have hN : deriv (pbLocal e z) z ≠ 0 :=
    deriv_pbLocal_ne_zero hU hC he (fun _ hw => ⟨U, hU.mem_nhds hw, hi⟩) hzD
  change deriv (fun w => chartAt ℂ (e z) (e w)) z ≠ 0 at hN
  rw [hF, pbQD_diagonal_formula, pbQD_diagonal_formula, mul_div_mul_right _ _ (pow_ne_zero _ hN)]

end Thurston
