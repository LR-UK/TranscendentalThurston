module

public import Thurston.Levy.AngularRatioLimit
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-! # Angular alignment of locally uniform limits on a buffered chart -/

open Set Filter Metric Topology MeasureTheory
noncomputable section

namespace Thurston

/-- A regular point of two nonzero limiting holomorphic coefficients
can be chosen in the same buffered chart. Vanishing sheet loss on its
smaller discs then fixes one positive ratio on the entire chart. -/
theorem exists_pos_ratio_of_locally_uniform_sheet_limits
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {Q R : ℂ → ℂ} (hQ : AnalyticOnNhd ℂ Q U) (hR : AnalyticOnNhd ℂ R U)
    (hQne : ∃ z ∈ U, Q z ≠ 0) (hRne : ∃ z ∈ U, R z ≠ 0)
    {q r : ℕ → ℂ → ℂ} (hq : ∀ n, ContinuousOn (q n) U) (hr : ∀ n, ContinuousOn (r n) U)
    (hqconv : TendstoLocallyUniformlyOn q Q atTop U)
    (hrconv : TendstoLocallyUniformlyOn r R atTop U)
    (hLoss : ∀ z : ℂ, ∀ δ > 0, closedBall z δ ⊆ U →
      Tendsto (fun n => ∫ w in ball z δ, ‖r n w‖ - quadraticProjection (q n w) (r n w)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ U, R z = c * Q z := by
  have hJoint : ∃ z ∈ U, Q z ≠ 0 ∧ R z ≠ 0 := by
    by_contra! h
    obtain ⟨z, hz, hzn⟩ := hQne
    have hEq : R =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hz, (hQ z hz).continuousAt.eventually_ne hzn] with x hx hxn
      exact h x hx hxn
    have hAll := hR.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hz hEq
    obtain ⟨x, hx, hxn⟩ := hRne
    exact hxn (hAll hx)
  obtain ⟨z, hz, hzq, hzr⟩ := hJoint
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ U ∧ Q w ≠ 0 :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).and
      ((hQ z hz).continuousAt.eventually_ne hzq)
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  let δ := ε / 2
  let D := ball z δ
  have hδ : 0 < δ := half_pos hε
  have hCD : closedBall z δ ⊆ ball z ε := closedBall_subset_ball (half_lt_self hε)
  have hDU : D ⊆ U := fun w hw => (hBall w (hCD (ball_subset_closedBall hw))).1
  have hClosed : closedBall z δ ⊆ U := fun w hw => (hBall w (hCD hw)).1
  have hDq : ∀ w ∈ D, Q w ≠ 0 := fun w hw => (hBall w (hCD (ball_subset_closedBall hw))).2
  have hRi (n : ℕ) : IntegrableOn (r n) D :=
    ((hr n).mono hClosed |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  exact exists_pos_const_mul_of_vanishing_quadratic_defect hU hUc isOpen_ball
    (convex_ball z δ).isPreconnected hDU hQ hR hDq (mem_ball_self hδ) hzr
    (fun n => (hq n).mono hDU) (fun n => (hr n).mono hDU)
    (fun _ hw => hqconv.tendsto_at (hDU hw)) (fun _ hw => hrconv.tendsto_at (hDU hw))
    hRi (hLoss z δ hδ hClosed)

end Thurston

