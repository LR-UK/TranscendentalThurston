module

public import Thurston.Levy.CommonChartLimits
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-! # Passing the quadratic change of coordinates to the limit -/

open Set Filter Topology Function Metric

noncomputable section

namespace Thurston

/-- Locally uniform convergence controls evaluation at a moving point in
the interior. One compact ball contains all sufficiently late points. -/
theorem tendsto_apply_of_tendstoLocallyUniformlyOn_at_moving_point
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    {w : ℂ} (hw : w ∈ U) (hf : ContinuousAt f w)
    {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 w)) :
    Tendsto (fun n => F n (p n)) atTop (𝓝 (f w)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hw)
  let K := closedBall w (r / 2)
  have hK : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hL := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF K hK
    (isCompact_closedBall _ _)
  have hP : ∀ᶠ n in atTop, p n ∈ K :=
    hp.eventually (closedBall_mem_nhds _ (half_pos hr))
  have hfp : Tendsto (fun n => f (p n)) atTop (𝓝 (f w)) := hf.tendsto.comp hp
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hP, Metric.tendstoUniformlyOn_iff.1 hL (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hfp (ε / 2) (half_pos hε)] with n hn hu hfv
  have hb : dist (F n (p n)) (f (p n)) < ε / 2 := by
    rw [dist_comm]
    exact hu (p n) hn
  have h := dist_triangle (F n (p n)) (f (p n)) (f w)
  linarith

/-- The local coefficient transformation for the approximating surfaces
continues to hold in the limit when the actual holomorphic chart changes
converge locally uniformly. Their derivative limits follow by Cauchy's
formula. -/
theorem quadratic_coeff_limit_change_of_chart
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {F H τn : ℕ → ℂ → ℂ} {f h τ : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hH : TendstoLocallyUniformlyOn H h atTop V)
    (hτ : TendstoLocallyUniformlyOn τn τ atTop V)
    (hFhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (hτhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) V)
    {z : ℂ} (hz : z ∈ V) (hτz : τ z ∈ U)
    (hcov : ∀ᶠ n in atTop, H n z = F n (τn n z) * deriv (τn n) z ^ 2) :
    h z = f (τ z) * deriv τ z ^ 2 := by
  have hfc := ((hF.differentiableOn hFhol hU).differentiableAt (hU.mem_nhds hτz)).continuousAt
  have hmove := tendsto_apply_of_tendstoLocallyUniformlyOn_at_moving_point hU hF hτz hfc
    (hτ.tendsto_at hz)
  have hd : Tendsto (fun n => deriv (τn n) z) atTop (𝓝 (deriv τ z)) :=
    (hτ.deriv hτhol hV).tendsto_at hz
  have hrhs : Tendsto (fun n => F n (τn n z) * deriv (τn n) z ^ 2) atTop
      (𝓝 (f (τ z) * deriv τ z ^ 2)) :=
    hmove.mul (hd.pow 2)
  have he : (fun n => F n (τn n z) * deriv (τn n) z ^ 2) =ᶠ[atTop]
      (fun n => H n z) := by
    filter_upwards [hcov] with n hn
    exact hn.symm
  exact tendsto_nhds_unique (hH.tendsto_at hz) (hrhs.congr' he)

end Thurston
