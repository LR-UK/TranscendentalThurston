module

public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Analysis.BranchProjection

@[expose] public section

/-! # Exact signed area transport for actual inverse branches -/

open Set Filter Topology Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Signed projection over an inverse-branch chart piece equals the integral
of the same projection in the ambient source chart of the branch image. -/
theorem setIntegral_quadraticProjection_inverseBranch_in_chart {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X}
    (a : X) {b : ℂ → Y} {D W : Set ℂ} (hD : IsOpen D) (hDa : D ⊆ (chartAt ℂ a).target)
    (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (hproj : EqOn (G ∘ b) (chartAt ℂ a).symm D) (hbi : InjOn b D)
    (y : Y) (hy : W ⊆ b ⁻¹' (chartAt ℂ y).source) :
    let B := fun w => chartAt ℂ y (b w)
    (∫ z in W, quadraticProjection (q a z) (pbQD r b z z)) =
      ∫ w in B '' W, quadraticProjection (liftQD q G y w) (r y w) := by
  intro B
  have hBd (z : ℂ) (hz : z ∈ W) : DifferentiableAt ℂ B z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (hy hz)).comp z (hb z (hWD hz)))
  have hBi : InjOn B W := fun z hz w hw e =>
    hbi (hWD hz) (hWD hw) ((chartAt ℂ y).injOn (hy hz) (hy hw) e)
  have hEq (z : ℂ) (hz : z ∈ W) :
      quadraticProjection (q a z) (pbQD r b z z) =
        quadraticProjection (liftQD q G y (B z) * deriv B z ^ 2) (r y (B z) * deriv B z ^ 2) := by
    rw [quadraticProjection_mul, norm_pow]
    exact quadraticProjection_inverseBranch hq hr a (hDa (hWD hz))
      (hb z (hWD hz)) (hG z (hWD hz))
      (Filter.eventuallyEq_of_mem (hD.mem_nhds (hWD hz)) hproj) y (hy hz)
  calc
    _ = ∫ z in W, quadraticProjection (liftQD q G y (B z) * deriv B z ^ 2)
        (r y (B z) * deriv B z ^ 2) := setIntegral_congr_fun hW hEq
    _ = _ := setIntegral_quadraticProjection_pullback hW hBd hBi (liftQD q G y) (r y)

/-- The signed projections through the fibre sum are summed term by term in
the actual target direction. -/
theorem integral_quadraticProjection_tsum_branches {ι : Type*} [Countable ι]
    {μ : Measure ℂ} {a : ℂ → ℂ} {b : ι → ℂ → ℂ}
    (ha : Measurable a) (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hfin : (∑' i, ∫⁻ z, ‖b i z‖ₑ ∂μ) ≠ ⊤) :
    (∫ z, quadraticProjection (a z) (∑' i, b i z) ∂μ) =
      ∑' i, ∫ z, quadraticProjection (a z) (b i z) ∂μ := by
  let u := fun z => star (a z) / (‖a z‖ : ℂ)
  have hum : Measurable u := (continuous_star.measurable.comp ha).div
    (Complex.continuous_ofReal.measurable.comp ha.norm)
  exact integral_branch_projection hb hum.aestronglyMeasurable
    (Eventually.of_forall fun z => norm_quadraticProjection_factor_le_one (a z)) hfin

end Thurston
