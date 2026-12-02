module

public import Thurston.Levy.PullbackMeromorphicQuadratic
public import Thurston.Levy.PuncturedDifferentialExtension

@[expose] public section

/-! # Recovering a punctured quadratic differential in a planar collar -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Pulling the ambient extension back to a planar collar gives the
same coefficient as pulling back the original punctured differential. -/
theorem pbQD_diagonal_extendPuncturedQD
    {U : TopologicalSpace.Opens X} (a : U) {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {b : ℂ → U} {z : ℂ} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) :
    pbQD (extendPuncturedQD a q) (fun w => (b w : X)) z z = pbQD q b z z := by
  let G (w : ℂ) : X := b w
  let y := G z
  have hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z := ((contMDiff_subtype_val (n := 1) (U := U) _).mdifferentiableAt one_ne_zero).comp _ hb
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hTarget : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hLeft : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv hy
  have hyu : y ∈ U := (b z).2
  have hInv := openInclusionInverse_holomorphic a hyu
  have hComp := pbQD_diagonal_comp_eq_liftQD hq hG hInv y hy
  change pbQD q (openInclusionInverse U a ∘ G) z z =
    liftQD q (openInclusionInverse U a) y (chartAt ℂ y y) *
      deriv (fun w => chartAt ℂ y (G w)) z ^ 2 at hComp
  have hId : openInclusionInverse U a ∘ G = b := by
    funext w
    exact Subtype.ext (openInclusionInverse_val a (b w).2)
  rw [hId] at hComp
  have hRaw : extendPuncturedQD a q y (chartAt ℂ y y) =
      liftQD q (openInclusionInverse U a) y (chartAt ℂ y y) := by
    simp [extendPuncturedQD, hTarget, hLeft, hyu]
  rw [pbQD_diagonal_formula, hRaw]
  exact hComp.symm

end Thurston
