module

public import Thurston.Analysis.PushforwardQD

@[expose] public section

/-! # The quadratic pushforward coefficient under composition of two arrows -/

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y Z X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- In a fixed target chart, the derivative of the composite is the product
of the derivatives in the source, intermediate and target coordinates. -/
theorem deriv_pairExpr_comp_at_source_center {G : Y → Z} {H : Z → X} {y : Y} (a : X)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hH : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (G y))
    (ha : H (G y) ∈ (chartAt ℂ a).source) :
    deriv (MS.pairExpr (H ∘ G) y a) (chartAt ℂ y y) =
      deriv (MS.pairExpr H (G y) a) (chartAt ℂ (G y) (G y)) *
        deriv (MS.pairExpr G y (G y)) (chartAt ℂ y y) := by
  let z := chartAt ℂ y y
  let e := chartAt ℂ (G y)
  let F := MS.pairExpr G y (G y)
  let T := MS.pairExpr H (G y) a
  let G' := G ∘ (chartAt ℂ y).symm
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hGy : G y ∈ e.source := mem_chart_source ℂ (G y)
  have hz : z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hz' : (chartAt ℂ y).symm z = y := (chartAt ℂ y).left_inv hy
  have hg₀ : G' z = G y := congrArg G hz'
  have hgM : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' z :=
    (hz'.symm ▸ hG).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hz)
  have hgsrc : G' z ∈ e.source := by rwa [hg₀]
  have hF : DifferentiableAt ℂ F z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (G y)) hgsrc).comp z hgM)
  have hfz : F z = e (G y) := congrArg e hg₀
  have htz : e (G y) ∈ e.target := e.map_source hGy
  have hzG : e.symm (e (G y)) = G y := e.left_inv hGy
  have htSrc : (H ∘ e.symm) (e (G y)) ∈ (chartAt ℂ a).source := by
    change H (e.symm (e (G y))) ∈ _
    rwa [hzG]
  have hH' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (e.symm (e (G y))) := by rwa [hzG]
  have hT : DifferentiableAt ℂ T (e (G y)) := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) htSrc).comp _
      (hH'.comp _ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (G y)) htz)))
  have heq : MS.pairExpr (H ∘ G) y a =ᶠ[𝓝 z] T ∘ F := by
    filter_upwards [hgM.continuousAt.eventually (e.open_source.mem_nhds (hg₀.symm ▸ hGy))] with w hw
    change chartAt ℂ a (H (G' w)) = chartAt ℂ a (H (e.symm (e (G' w))))
    rw [e.left_inv hw]
  change deriv (MS.pairExpr (H ∘ G) y a) z = deriv T (e (G y)) * deriv F z
  rw [heq.deriv_eq, ← hfz]
  exact deriv_comp z (hfz.symm ▸ hT) hF

/-- The contribution from a single inverse germ divides by the square
of each of the two forward derivatives in succession. -/
theorem pushforwardQDTerm_comp {q : Y → ℂ → ℂ} {G : Y → Z} {H : Z → X} {y : Y} (a : X)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hH : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (G y))
    (ha : H (G y) ∈ (chartAt ℂ a).source) :
    pushforwardQDTerm q (H ∘ G) a y =
      pushforwardQDTerm q G (G y) y / deriv (MS.pairExpr H (G y) a) (chartAt ℂ (G y) (G y)) ^ 2 := by
  simp only [pushforwardQDTerm, deriv_pairExpr_comp_at_source_center a hG hH ha, mul_pow,
    div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end Thurston
