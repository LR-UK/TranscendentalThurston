module

public import Thurston.MS.HarnackShrink
public import Thurston.MS.CorrectionDisplacement
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

@[expose] public section

/-! # Bounded hyperbolic displacement fixes boundary points

If `w ∈ Δ` and `v ∈ Δ` are at hyperbolic distance at most `C`, and `ξ` is on the unit circle,
then `‖v - ξ‖ ≤ 2 (‖w - ξ‖ / 2) ^ c` with `c = (1 - tanh C) / (1 + tanh C) > 0`
(`norm_sub_le_of_hyperbolicDist_le`). This is `norm_le_of_harnack` applied to
`u ↦ g_{-w}(u) - ξ`, with `g_{-w}` the disc automorphism sending `0` to `w`.

**Consequence** (`eq_of_tendsto_of_hyperbolicDist_le`). Let `F` be continuous on the closed disc
and map the points `w_n → ξ` into the disc with bounded hyperbolic displacement. Then `F ξ = ξ`.

This is the boundary step of the ideal-boundary argument. A lift `F` of a self-map of a
finite-type hyperbolic surface, commuting with the deck group, has bounded displacement on the
preimage of a compact core. So `F` fixes every point of the circle approached by that preimage.
-/

open Set Metric Filter Topology TauCeti

namespace Thurston.MS

theorem norm_sub_le_of_hyperbolicDist_le {w v ξ : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1)
    (hξ : ‖ξ‖ = 1) {C : ℝ} (h : hyperbolicDist w v ≤ C) :
    ‖v - ξ‖ ≤ 2 * (‖w - ξ‖ / 2) ^ ((1 - Real.tanh C) / (1 + Real.tanh C)) := by
  have hnw : ‖-w‖ < 1 := by rwa [norm_neg]
  set f : ℂ → ℂ := fun u => diskAut (-w) u - ξ with hfdef
  have hf : DifferentiableOn ℂ f (ball 0 1) := fun u hu =>
    ((diskAut_differentiableAt (-w) u hnw (mem_ball_zero_iff.1 hu).le).sub_const
      ξ).differentiableWithinAt
  have hne : ∀ u ∈ ball (0 : ℂ) 1, f u ≠ 0 := by
    intro u hu h0
    have h1 := diskAut_maps_disk_to_disk (-w) u hnw (mem_ball_zero_iff.1 hu)
    rw [sub_eq_zero.1 h0, hξ] at h1
    exact lt_irrefl _ h1
  have hB : ∀ u ∈ ball (0 : ℂ) 1, ‖f u‖ ≤ 2 := by
    intro u hu
    have h1 := diskAut_maps_disk_to_disk (-w) u hnw (mem_ball_zero_iff.1 hu)
    calc ‖f u‖ ≤ ‖diskAut (-w) u‖ + ‖ξ‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [hξ]; linarith
  -- the point `u₀ = g_w(v)` with `g_{-w}(u₀) = v`
  set u₀ := diskAut w v with hu₀
  have hvu : diskAut (-w) u₀ = v := diskAut_neg_diskAut hw hv.le
  have hp : ‖u₀‖ = pseudoHyperbolicExpr v w := by
    simp only [hu₀, diskAut, pseudoHyperbolicExpr_def]
    rfl
  have hpI := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hv hw
  have hu₀le : ‖u₀‖ ≤ Real.tanh C := by
    rw [hp]
    have h' : Real.artanh (pseudoHyperbolicExpr v w) ≤ C := by
      rw [← hyperbolicDist_def, hyperbolicDist_comm]
      exact h
    calc pseudoHyperbolicExpr v w = Real.tanh (Real.artanh (pseudoHyperbolicExpr v w)) :=
          (Real.tanh_artanh hpI).symm
      _ ≤ Real.tanh C := Real.tanh_strictMono.monotone h'
  have key := norm_le_of_harnack hf hne hB (Real.tanh_lt_one C) hu₀le
  have hf0 : f 0 = w - ξ := by simp [hfdef, diskAut]
  have hfu : f u₀ = v - ξ := by simp only [hfdef, hvu]
  rwa [hfu, hf0] at key

/-- **Bounded displacement fixes boundary points.** -/
theorem eq_of_tendsto_of_hyperbolicDist_le {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ < 1) (hFw : ∀ n, ‖F (w n)‖ < 1)
    (hlim : Tendsto w atTop (𝓝 ξ)) {C : ℝ} (hC : ∀ n, hyperbolicDist (w n) (F (w n)) ≤ C) :
    F ξ = ξ := by
  set c := (1 - Real.tanh C) / (1 + Real.tanh C) with hc
  have hcpos : 0 < c := by
    have h1 := Real.tanh_lt_one C
    have h2 : -1 < Real.tanh C := by
      have := Real.tanh_lt_one (-C)
      rw [Real.tanh_neg] at this
      linarith
    exact div_pos (by linarith) (by linarith)
  -- `F (w n) → F ξ`
  have hξmem : ξ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hξ.le
  have hwin : Tendsto w atTop (𝓝[closedBall 0 1] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.2 (hw n).le⟩
  have h1 : Tendsto (fun n => F (w n)) atTop (𝓝 (F ξ)) := (hF ξ hξmem).tendsto.comp hwin
  -- `F (w n) → ξ`
  have hbound : ∀ n, ‖F (w n) - ξ‖ ≤ 2 * (‖w n - ξ‖ / 2) ^ c := fun n =>
    norm_sub_le_of_hyperbolicDist_le (hw n) (hFw n) hξ (hC n)
  have hsmall : Tendsto (fun n => 2 * (‖w n - ξ‖ / 2) ^ c) atTop (𝓝 0) := by
    have hn : Tendsto (fun n => ‖w n - ξ‖ / 2) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).div_const 2
      simpa using this
    have hr : Tendsto (fun n => (‖w n - ξ‖ / 2) ^ c) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 c (Or.inr hcpos.le)).tendsto.comp hn
      rw [Real.zero_rpow hcpos.ne'] at this
      exact this
    simpa using hr.const_mul 2
  have h2 : Tendsto (fun n => F (w n)) atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) hbound hsmall
  exact tendsto_nhds_unique h1 h2

end Thurston.MS
