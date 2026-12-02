module

public import Thurston.Analysis.TransverseSpeedContinuity
public import Thurston.Analysis.TransverseAnnulus

@[expose] public section

/-! # Transverse speeds of paths in surface charts -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The two chart velocities transform by the holomorphic chain rule.
If one velocity is undefined, both totalised derivatives are zero. -/
theorem deriv_chart_path_transition {Γ : ℝ → Y} {t : ℝ} (hΓ : ContinuousAt Γ t)
    {x y : Y} (hx : Γ t ∈ (chartAt ℂ x).source) (hy : Γ t ∈ (chartAt ℂ y).source) :
    deriv (chartAt ℂ y ∘ Γ) t =
      deriv (chartTransition y x) (chartAt ℂ x (Γ t)) * deriv (chartAt ℂ x ∘ Γ) t := by
  let fx := chartAt ℂ x ∘ Γ
  let fy := chartAt ℂ y ∘ Γ
  have hxy : (chartAt ℂ x).symm (fx t) ∈ (chartAt ℂ y).source := by
    change (chartAt ℂ x).symm (chartAt ℂ x (Γ t)) ∈ _
    simpa only [(chartAt ℂ x).left_inv hx] using hy
  have hyx : (chartAt ℂ y).symm (fy t) ∈ (chartAt ℂ x).source := by
    change (chartAt ℂ y).symm (chartAt ℂ y (Γ t)) ∈ _
    simpa only [(chartAt ℂ y).left_inv hy] using hx
  have hdxy := s23_transition_differentiableAt y x ((chartAt ℂ x).map_source hx) hxy
  have hdyx := s23_transition_differentiableAt x y ((chartAt ℂ y).map_source hy) hyx
  have hevX := hΓ.eventually ((chartAt ℂ x).open_source.mem_nhds hx)
  have hevY := hΓ.eventually ((chartAt ℂ y).open_source.mem_nhds hy)
  have hexy : fy =ᶠ[𝓝 t] chartTransition y x ∘ fx := by
    filter_upwards [hevX] with s hs
    change chartAt ℂ y (Γ s) = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x (Γ s)))
    rw [(chartAt ℂ x).left_inv hs]
  have heyx : fx =ᶠ[𝓝 t] chartTransition x y ∘ fy := by
    filter_upwards [hevY] with s hs
    change chartAt ℂ x (Γ s) = chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y (Γ s)))
    rw [(chartAt ℂ y).left_inv hs]
  change deriv fy t = deriv (chartTransition y x) (fx t) * deriv fx t
  by_cases h : DifferentiableAt ℝ fx t
  · exact ((hdxy.hasDerivAt.comp t h.hasDerivAt).congr_of_eventuallyEq hexy).deriv
  · have h' : ¬ DifferentiableAt ℝ fy t := fun hf =>
      h (((hdyx.hasDerivAt.comp t hf.hasDerivAt).differentiableAt).congr_of_eventuallyEq heyx)
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', mul_zero]

/-- The transverse speed is independent of the chart used to
differentiate a continuous path. -/
theorem transverseSpeed_chart_path {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {Γ : ℝ → Y} {t : ℝ} (hΓ : ContinuousAt Γ t)
    {x y : Y} (hx : Γ t ∈ (chartAt ℂ x).source) (hy : Γ t ∈ (chartAt ℂ y).source) :
    transverseSpeed (q x (chartAt ℂ x (Γ t))) (deriv (chartAt ℂ x ∘ Γ) t) =
      transverseSpeed (q y (chartAt ℂ y (Γ t))) (deriv (chartAt ℂ y ∘ Γ) t) := by
  have hL := s26u_law hq x y ((chartAt ℂ x).map_source hx)
    (show (chartAt ℂ x).symm (chartAt ℂ x (Γ t)) ∈ (chartAt ℂ y).source by
      rwa [(chartAt ℂ x).left_inv hx])
  have he : chartTransition y x (chartAt ℂ x (Γ t)) = chartAt ℂ y (Γ t) := by
    unfold chartTransition
    rw [(chartAt ℂ x).left_inv hx]
  rw [he] at hL
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (q y (chartAt ℂ y (Γ t))) zero_lt_two
  rw [hL, ← hb, ← mul_pow, transverseSpeed_of_sq, transverseSpeed_of_sq,
    deriv_chart_path_transition hΓ hx hy, mul_assoc]

end Thurston