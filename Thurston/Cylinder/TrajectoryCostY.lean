module

public import Thurston.Cylinder.TrajectoryCostSurface
public import TauCeti.Geometry.Manifold.Riemannian.Distance

@[expose] public section

/-! # The trajectory cost on the surface itself (Q0002 step L5(e), assembled)

On a compact connected Riemann surface `Y` with a continuous Riemannian metric `g` (for example,
the background metric of `exists_bgRiemannianMetric`), install Tau Ceti's
`MetricSpace.ofRiemannianMetric`. Its topology is definitionally the original one, and it satisfies
`IsRiemannianManifold`. With the comparison constant `c₀` of `bg_comparison`, every unit-speed
trajectory piece on which the weight is at least `λ |q|^{1/2}/σ` costs at least `(λ c₀/4)(b - a)` in
weighted variation for this metric.

* `bg_traj_cost`.
-/

open Set Filter Topology MeasureTheory LiZhongQC Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

attribute [local instance] realManifold

variable [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)]
  [IsContinuousRiemannianBundle ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)]

-- The defeq check between the metric topology and the original topology is expensive.
set_option maxHeartbeats 1000000 in
/-- **The dyadic trajectory cost on `Y`**, for the Riemannian path metric of `g`, uniformly over
quadratic differentials, weights and trajectories. -/
theorem bg_traj_cost [T3Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {q : Y → ℂ → ℂ}, IsHolQuadDiff q → ∀ {w : Y → ℝ≥0∞} {lam : ℝ}
      {γ : ℝ → Y} {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, s26v_IsTrajAt q γ t) →
      (∀ t ∈ Icc a b, 0 < lam * qRatio ψ q (γ t)) →
      (∀ t ∈ Icc a b, ENNReal.ofReal (lam * qRatio ψ q (γ t)) ≤ w (γ t)) →
      ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤
        @wVarOn Y (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y).toPseudoMetricSpace w γ
          (Icc a b) := by
  obtain ⟨c, C, hc, -, hcmp⟩ := bg_comparison hψ
  refine ⟨c, hc, fun hq w lam γ a b hab hγ hFpos hw => ?_⟩
  let : MetricSpace Y := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y
  -- the charted-space instances of the original topology serve the metric topology (defeq)
  exact @traj_wVarOn_ge' Y this (by exact (inferInstance : ChartedSpace ℂ Y))
    (by exact (inferInstance : IsManifold 𝓘(ℂ) ω Y)) ‹RiemannianBundle _› _
    ‹IsContinuousRiemannianBundle ℂ _› _ ψ hψ c (fun y v => (hcmp y v).1) _ hq w lam γ a b hab hγ
    hFpos hw


-- The defeq check between the metric topology and the original topology is expensive.
set_option maxHeartbeats 1000000 in
/-- **The dyadic trajectory cost on `Y`, localised** (ANSWER Q0010): as `bg_traj_cost`, with the
global holomorphy of `q` replaced by continuity of `|q|^{1/2}/σ` along the segment (both time
directions are covered by the segment `[a, b]` of either orientation of the trajectory). -/
theorem bg_traj_cost_local [T3Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {q : Y → ℂ → ℂ} {w : Y → ℝ≥0∞} {lam : ℝ}
      {γ : ℝ → Y} {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, s26v_IsTrajAt q γ t) →
      (∀ t ∈ Icc a b, ContinuousAt (qRatio ψ q) (γ t)) →
      (∀ t ∈ Icc a b, 0 < lam * qRatio ψ q (γ t)) →
      (∀ t ∈ Icc a b, ENNReal.ofReal (lam * qRatio ψ q (γ t)) ≤ w (γ t)) →
      ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤
        @wVarOn Y (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y).toPseudoMetricSpace w γ
          (Icc a b) := by
  obtain ⟨c, C, hc, -, hcmp⟩ := bg_comparison hψ
  refine ⟨c, hc, fun {q} {w} {lam} {γ} {a} {b} hab hγ hqc hFpos hw => ?_⟩
  let : MetricSpace Y := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y
  exact @traj_wVarOn_ge_of_cont Y this (by exact (inferInstance : ChartedSpace ℂ Y))
    (by exact (inferInstance : IsManifold 𝓘(ℂ) ω Y)) ‹RiemannianBundle _› _
    ‹IsContinuousRiemannianBundle ℂ _› _ ψ hψ c (fun y v => (hcmp y v).1) q w lam γ a b hab hγ
    hqc hFpos hw
end Thurston
