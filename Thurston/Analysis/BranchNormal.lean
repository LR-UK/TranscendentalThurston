module

public import Thurston.Cylinder.QUpperTest
public import Thurston.Analysis.BranchCancellation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Holomorphic inverse-branch sums in a target coordinate -/

open Set Filter Function MeasureTheory LiZhongQC Metric
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A holomorphic branch has a holomorphic quadratic-differential coefficient
in the fixed planar coordinate. -/
theorem differentiableOn_pbQD_diagonal {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {e : ℂ → Y} {U : Set ℂ} (hU : IsOpen U)
    (he : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    DifferentiableOn ℂ (fun z => pbQD q e z z) U := by
  intro z hz
  have hec : ContinuousOn e U := fun t ht => (he t ht).continuousAt.continuousWithinAt
  have hself : z ∈ pbDom e U z := mem_pbDom_iff.2
    ⟨by simp, by simpa using hz, by simp⟩
  have hN := (isOpen_pbDom hU hec z).mem_nhds hself
  apply DifferentiableAt.differentiableWithinAt
  refine ((differentiableOn_pbQD hq hU hec he z).differentiableAt hN).congr_of_eventuallyEq ?_
  filter_upwards [hN] with w hw
  exact pbQD_self_eq hq hU he
    (by simpa using (mem_pbDom_iff.1 hw).2.1) (by simpa using (mem_pbDom_iff.1 hw).2.2)

/-- Finite total area on countably many holomorphic branches gives a holomorphic
integrable sum on the target disc, with area at most the sum of branch areas. -/
theorem differentiableOn_integrableOn_tsum_of_branch_areas {ι : Type*} [Countable ι]
    {b : ι → ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hb : ∀ i, DifferentiableOn ℂ (b i) (ball z₀ R))
    (hfin : (∑' i, ∫⁻ z in ball z₀ R, ‖b i z‖ₑ) ≠ ⊤) :
    DifferentiableOn ℂ (fun z => ∑' i, b i z) (ball z₀ R) ∧
      IntegrableOn (fun z => ∑' i, b i z) (ball z₀ R) ∧
      (∫⁻ z in ball z₀ R, ‖∑' i, b i z‖ₑ) ≤ ∑' i, ∫⁻ z in ball z₀ R, ‖b i z‖ₑ := by
  let μ : Measure ℂ := volume.restrict (ball z₀ R)
  have hm (i : ι) : AEStronglyMeasurable (b i) μ :=
    (hb i).continuousOn.aestronglyMeasurable measurableSet_ball
  have hi (i : ι) : Integrable (b i) μ :=
    ⟨hm i, hasFiniteIntegral_iff_eNorm.2 ((le_tsum (fun i => ∫⁻ z, ‖b i z‖ₑ ∂μ) i).trans_lt hfin.lt_top)⟩
  have hs : Summable (fun i => ∫ z in ball z₀ R, ‖b i z‖) := by
    refine (ENNReal.summable_toReal hfin).congr fun i => ?_
    exact (integral_norm_eq_lintegral_eNorm (hm i)).symm
  have hd := differentiableOn_tsum_of_summable_branch_areas hb (fun i => (hi i).norm) hs
  have hle : (∫⁻ z, ‖∑' i, b i z‖ₑ ∂μ) ≤ ∑' i, ∫⁻ z, ‖b i z‖ₑ ∂μ := by
    rw [← lintegral_tsum (fun i => (hm i).aemeasurable.eNorm)]
    exact lintegral_mono fun z => eNorm_tsum_le_tsum_eNorm
  exact ⟨hd, ⟨hd.continuousOn.aestronglyMeasurable measurableSet_ball,
    hasFiniteIntegral_iff_eNorm.2 (hle.trans_lt hfin.lt_top)⟩, hle⟩

end Thurston

