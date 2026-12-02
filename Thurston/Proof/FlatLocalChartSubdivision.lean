module

public import Thurston.Proof.FlatPiecewiseChartLipschitz
public import Thurston.Proof.FlatVariationSubdivision
public import Thurston.Levy.CapBandChart

@[expose] public section

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A finite piecewise smooth chart decomposition has local Lipschitz
coordinates suitable for intrinsic flat length. -/
theorem exists_local_lipschitz_chart_of_piecewise_smooth
    {a b : X} (γ : Path a b) {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : Fin n → ℝ → ℂ)
    (h : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn γ.extend ((e i).symm ∘ p i) J)
    {s t : ℝ} (hs : τ 0 ≤ s) (ht : t ≤ τ (Fin.last n)) (u : ℝ) :
    ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 u ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t) := by
  let y := γ.extend u
  let d := chartAt ℂ y
  have hU : γ.extend ⁻¹' d.source ∈ 𝓝 u :=
    γ.continuous_extend.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds (mem_chart_source ℂ y))
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 hU
  let l := max s (u - δ / 2)
  let r := min t (u + δ / 2)
  have hMap : MapsTo γ.extend (Icc l r) d.source := by
    intro w hw
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h₁ := (le_max_right s (u - δ / 2)).trans hw.1
    have h₂ := hw.2.trans (min_le_right t (u + δ / 2))
    constructor <;> linarith
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_piecewise_smooth_charts γ.extend τ hτ e he p h
    d (IsManifold.chart_mem_maximalAtlas y) (hs.trans (le_max_left _ _))
    ((min_le_left _ _).trans ht) hMap
  have hB' : Metric.ball u (δ / 2) ⊆ Metric.ball u δ :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨y, Metric.ball u (δ / 2), Metric.ball_mem_nhds _ (by positivity),
    image_subset_iff.2 (hB'.trans hB), K, hK.mono ?_⟩
  intro w hw
  have hI := hw.1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hI
  exact ⟨max_le hw.2.1 (by linarith [hI.1]), le_min hw.2.2 (by linarith [hI.2])⟩

end Thurston

