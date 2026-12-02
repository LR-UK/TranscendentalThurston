module

public import Thurston.Analysis.PushforwardLocal

@[expose] public section

/-! # The actual covering pushforward is a holomorphic quadratic differential -/

open Set Filter Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Finite absolute area gives a normal holomorphic pushforward on the target
of the covering. This identifies the quadratic differential globally by its
intrinsic sum over inverse images. -/
theorem isHolQuadDiff_pushforwardQD {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    IsHolQuadDiff (pushforwardQD q G V) := by
  refine ⟨isDiffFamily_pushforwardQD q hG, fun a z hz => ?_⟩
  obtain ⟨R, hR, hD⟩ := Metric.mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds hz)
  obtain ⟨b, hb, hbi, hdisj, -, heq⟩ :=
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := q) hV hcov hG a hR hD
  haveI : Countable ((fun y : V => G y) ⁻¹' {(chartAt ℂ a).symm z}) :=
    hcov.countable_fibre ((chartAt ℂ a).symm z)
  have hbd i w hw := (hb i w hw).2.1
  have hArea := tsum_lintegral_pbQD_le_quadDiffNorm hq b (fun _ => isOpen_ball) hbd hbi hdisj
  have hsum := differentiableOn_integrableOn_tsum_of_branch_areas
    (fun i => differentiableOn_pbQD_diagonal hq isOpen_ball (hbd i)) (by
      simp only [← ofReal_norm]
      exact ne_top_of_le_ne_top hfin hArea)
  exact ((hsum.1.congr heq).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).differentiableWithinAt

end Thurston
