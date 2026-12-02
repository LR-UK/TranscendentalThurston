module

public import Thurston.Levy.RealRatio
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! # Vanishing angular defect identifies the limit differential -/

open Set Filter Topology Metric MeasureTheory

namespace Thurston

/-- If nonnegative functions converge locally uniformly and their integrals tend to zero,
their continuous limit vanishes pointwise on the open set. -/
theorem eq_zero_of_locallyUniformlyOn_integral_tendsto_zero {U : Set ℂ}
    (hU : IsOpen U) {F : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hfc : ContinuousOn f U) (hf : ∀ z ∈ U, 0 ≤ f z)
    (hF : ∀ n z, z ∈ U → 0 ≤ F n z) (hI : ∀ n, IntegrableOn (F n) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    (hzero : Tendsto (fun n => ∫ z in U, F n z) atTop (𝓝 0)) :
    ∀ z ∈ U, f z = 0 := by
  intro z hz
  by_contra hn
  let δ := f z / 4
  have hδ : 0 < δ := div_pos (lt_of_le_of_ne (hf z hz) (Ne.symm hn)) (by norm_num)
  have hO : IsOpen (U ∩ f ⁻¹' Ioi (2 * δ)) := hfc.isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hO z ⟨hz, by
    show 2 * δ < f z
    dsimp [δ] at *
    linarith⟩
  have hr₂ : 0 < r / 2 := half_pos hr
  have hsub : closedBall z (r / 2) ⊆ U ∩ f ⁻¹' Ioi (2 * δ) :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hconv' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _
    (hsub.trans inter_subset_left) (isCompact_closedBall _ _)
  have hF' : ∀ᶠ n in atTop, ∀ w ∈ ball z (r / 2), δ ≤ F n w := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv' δ hδ] with n hn w hw
    have hi := hn w (ball_subset_closedBall hw)
    rw [Real.dist_eq, abs_lt] at hi
    have hfw : 2 * δ < f w := (hsub (ball_subset_closedBall hw)).2
    linarith [hi.1, hi.2]
  have hle : ∀ᶠ n in atTop, δ * volume.real (ball z (r / 2)) ≤ ∫ w in U, F n w := by
    filter_upwards [hF'] with n hn
    have hB : ball z (r / 2) ⊆ U := ball_subset_closedBall.trans (hsub.trans inter_subset_left)
    calc
      δ * volume.real (ball z (r / 2)) = ∫ _ in ball z (r / 2), δ := by simp [mul_comm]
      _ ≤ ∫ w in ball z (r / 2), F n w :=
        setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) ((hI n).mono_set hB)
          measurableSet_ball hn
      _ ≤ ∫ w in U, F n w :=
        setIntegral_mono_set (hI n) ((ae_restrict_mem hU.measurableSet).mono (hF n))
          (Eventually.of_forall hB)
  have hpos : 0 < δ * volume.real (ball z (r / 2)) := by
    refine mul_pos hδ (ENNReal.toReal_pos (measure_ball_pos volume z hr₂).ne' measure_ball_lt_top.ne)
  exact hpos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hzero hle)

open Complex

/-- When the local angle defect vanishes, a nonzero limit sheet is a positive
constant multiple of the target differential. -/
theorem exists_pos_const_mul_of_zero_defect {R Q : ℂ → ℂ} {U D : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hR : AnalyticOnNhd ℂ R U) (hQ : AnalyticOnNhd ℂ Q U)
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hDU : D ⊆ U) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hQ0 : ∀ z ∈ D, Q z ≠ 0) (hR0 : R z₀ ≠ 0)
    (hdef : ∀ z ∈ D, ‖R z / Q z‖ - (R z / Q z).re = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ U, R z = c * Q z := by
  have hre (z : ℂ) (hz : z ∈ D) : ‖R z / Q z‖ = (R z / Q z).re :=
    sub_eq_zero.1 (hdef z hz)
  have him (z : ℂ) (hz : z ∈ D) : (R z / Q z).im = 0 := by
    have h := Complex.normSq_eq_norm_sq (R z / Q z)
    rw [Complex.normSq_apply, hre z hz] at h
    nlinarith [sq_nonneg (R z / Q z).im]
  obtain ⟨c, h⟩ := eqOn_const_mul_of_ratio_real hU hc hR hQ hDo hDc hDU hz₀ hQ0 him
  have hratio : R z₀ / Q z₀ = (c : ℂ) := by rw [h z₀ (hDU hz₀), mul_div_cancel_right₀ _ (hQ0 z₀ hz₀)]
  have hpos := norm_pos_iff.2 (div_ne_zero hR0 (hQ0 z₀ hz₀))
  rw [hre z₀ hz₀, hratio, Complex.ofReal_re] at hpos
  exact ⟨c, hpos, h⟩

end Thurston

