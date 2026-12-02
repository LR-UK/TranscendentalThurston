module

public import Thurston.Analysis.BranchProjectionTransport

@[expose] public section

/-! # Composition of a quadratic coefficient with a planar change of parameter -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The diagonal quadratic coefficient changes by the square of the
derivative under a holomorphic planar reparametrisation. -/
theorem pbQD_diagonal_comp_complex
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {b : ℂ → Y} {τ : ℂ → ℂ} {z : ℂ}
    (hτ : DifferentiableAt ℂ τ z) (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (τ z)) :
    pbQD q (b ∘ τ) z z = pbQD q b (τ z) (τ z) * deriv τ z ^ 2 := by
  have hM : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) τ z := mdifferentiableAt_iff_differentiableAt.2 hτ
  have h := pbQD_diagonal_comp_eq_liftQD hq hM hb (τ z) (mem_chart_source ℂ (τ z))
  have hRefl : chartAt ℂ (τ z) = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  rw [hRefl] at h
  change pbQD q (b ∘ τ) z z = liftQD q b (τ z) (τ z) * deriv τ z ^ 2 at h
  have he : liftQD q b (τ z) (τ z) = pbQD q b (τ z) (τ z) := by
    unfold liftQD pbQD pbLocal
    rw [show (chartAt ℂ (τ z)).symm (τ z) = τ z by rw [hRefl]; rfl]
    rfl
  rwa [he] at h

end Thurston