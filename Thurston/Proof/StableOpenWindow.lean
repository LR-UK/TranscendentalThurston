module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Set Metric Filter Topology

namespace Thurston

/-- A locally uniform limit whose value lies in an open target has a
smaller source window on which the moving maps land in that target. -/
theorem exists_window_eventually_mapsTo_of_locallyUniform
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {g : ℂ → ℂ} (hg : ContinuousOn g U) {v : ℕ → ℂ → ℂ}
    (hLim : TendstoLocallyUniformlyOn v g atTop U)
    {x : ℂ} (hx : x ∈ U) (hVx : g x ∈ V) :
    ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ MapsTo g W V ∧
      ∀ᶠ n in atTop, MapsTo (v n) W V := by
  obtain ⟨R, hR, hTarget⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hVx)
  have hε : 0 < R / 2 := half_pos hR
  have hAround : U ∩ g ⁻¹' ball (g x) (R / 2) ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) ((hg.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
      (ball_mem_nhds _ hε))
  obtain ⟨r, hr, hSource⟩ := Metric.mem_nhds_iff.1 hAround
  let K := closedBall x (r / 2)
  have hK : K ⊆ U ∩ g ⁻¹' ball (g x) (R / 2) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hSource
  have hUni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hLim K
    (hK.trans inter_subset_left) (isCompact_closedBall x (r / 2))
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (half_pos hr),
    (ball_subset_closedBall.trans hK).trans inter_subset_left, ?_, ?_⟩
  · intro z hz
    apply hTarget
    exact mem_ball.mpr ((mem_ball.mp (hK (ball_subset_closedBall hz)).2).trans (half_lt_self hR))
  · filter_upwards [(tendstoUniformlyOn_iff.1 hUni) (R / 2) hε] with n hn
    intro z hz
    have hzK : z ∈ K := ball_subset_closedBall hz
    have hDist : dist (v n z) (g z) < R / 2 := by
      simpa only [dist_comm] using hn z hzK
    have hLimit : dist (g z) (g x) < R / 2 := mem_ball.mp (hK hzK).2
    apply hTarget
    exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith))

end Thurston

