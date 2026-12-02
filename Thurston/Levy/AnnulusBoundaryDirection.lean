module

public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Positive boundary directions of a holomorphic function on an annulus -/

open Set Metric Complex MeasureTheory
noncomputable section

namespace Thurston

/-- The unnormalized angular mean of a holomorphic function agrees
on the two boundary circles of a closed annulus. -/
theorem intervalIntegral_circleMap_eq_of_holomorphic_annulus
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) {F : ℂ → ℂ}
    (hC : ContinuousOn F (closedBall (0 : ℂ) R \ ball 0 r))
    (hD : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ F z) :
    (∫ t in (0 : ℝ)..2 * Real.pi, F (circleMap 0 R t)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, F (circleMap 0 r t) := by
  have hMean (s : ℝ) (hs : 0 < s) :
      (∮ z in C((0 : ℂ), s), (z - 0)⁻¹ • F z) =
        Complex.I * (∫ t in (0 : ℝ)..2 * Real.pi, F (circleMap 0 s t)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    have hn : circleMap (0 : ℂ) s t ≠ 0 := circleMap_ne_center hs.ne'
    field_simp
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hR (s := ∅) countable_empty hC (fun z hz => hD z hz.1)
  rw [hMean R (hr.trans_le hR), hMean r hr] at h
  exact mul_left_cancel₀ Complex.I_ne_zero h

/-- If the boundary values of a nonvanishing holomorphic direction
lie on positive rays, the two circles have the same direction.
A common angular mean lies on each ray and has positive modulus. -/
theorem unit_directions_eq_of_positive_annulus_boundaries
    {r R : ℝ} (hr : 0 < r) (hR : r < R) {F : ℂ → ℂ}
    (hC : ContinuousOn F (closedBall (0 : ℂ) R \ ball 0 r))
    (hD : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ F z)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hInner : ∀ z ∈ sphere (0 : ℂ) r, ∃ a : ℝ, 0 < a ∧ v * F z = a)
    (hOuter : ∀ z ∈ sphere (0 : ℂ) R, ∃ a : ℝ, 0 < a ∧ w * F z = a) :
    v = w := by
  let M (s : ℝ) := ∫ t in (0 : ℝ)..2 * Real.pi, F (circleMap 0 s t)
  have hEq : M R = M r := intervalIntegral_circleMap_eq_of_holomorphic_annulus hr hR.le hC hD
  have hAvg (s : ℝ) (hs : r ≤ s) (hsR : s ≤ R) (u : ℂ)
      (hPos : ∀ z ∈ sphere (0 : ℂ) s, ∃ a : ℝ, 0 < a ∧ u * F z = a) :
      ∃ a : ℝ, 0 < a ∧ u * M s = a := by
    have hs0 : 0 < s := hr.trans_le hs
    have hCircle (t : ℝ) : circleMap 0 s t ∈ sphere (0 : ℂ) s := circleMap_mem_sphere _ hs0.le _
    have hBand : sphere (0 : ℂ) s ⊆ closedBall 0 R \ ball 0 r := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨mem_closedBall_zero_iff.2 (hz.trans_le hsR), fun h => hs.not_gt (hz ▸ mem_ball_zero_iff.1 h)⟩
    let A (t : ℝ) := (u * F (circleMap 0 s t)).re
    have hA (t : ℝ) : 0 < A t ∧ u * F (circleMap 0 s t) = (A t : ℂ) := by
      obtain ⟨c, hc, he⟩ := hPos _ (hCircle t)
      change 0 < (u * F (circleMap 0 s t)).re ∧
        u * F (circleMap 0 s t) = ((u * F (circleMap 0 s t)).re : ℂ)
      rw [he]
      exact ⟨by simpa using hc, by simp⟩
    have hAc : ContinuousOn A (Icc (0 : ℝ) (2 * Real.pi)) :=
      Complex.continuous_re.comp_continuousOn
        (((hC.mono hBand).comp_continuous (continuous_circleMap _ _) hCircle).continuousOn.const_mul u)
    have hAint := intervalIntegral.integral_pos Real.two_pi_pos hAc (fun t _ => (hA t).1.le)
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, (hA 0).1⟩
    refine ⟨∫ t in (0 : ℝ)..2 * Real.pi, A t, hAint, ?_⟩
    calc u * M s = ∫ t in (0 : ℝ)..2 * Real.pi, u * F (circleMap 0 s t) := by
           simp only [M, intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..2 * Real.pi, (A t : ℂ) :=
        intervalIntegral.integral_congr fun t _ => (hA t).2
      _ = _ := intervalIntegral.integral_ofReal
  obtain ⟨a, ha, he⟩ := hAvg r le_rfl hR.le v hInner
  obtain ⟨b, hb, hf⟩ := hAvg R hR.le le_rfl w hOuter
  rw [hEq] at hf
  have haM : ‖M r‖ = a := by
    simpa only [norm_mul, hv, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] using congrArg norm he
  have hbM : ‖M r‖ = b := by
    simpa only [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg hb.le] using congrArg norm hf
  have hne : M r ≠ 0 := fun hz => ha.ne' (by simpa [hz] using haM.symm)
  exact mul_right_cancel₀ hne (he.trans ((congrArg Complex.ofReal (haM.symm.trans hbM)).trans hf.symm))

end Thurston

