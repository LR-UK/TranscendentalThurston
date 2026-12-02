module

public import Thurston.Analysis.SubMeanHolo
public import Thurston.Modulus.LengthArea
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! # Small flat area near a marked puncture (`thm:levy`; Option 3, Stage 7.3)

Manuscript: "Original marked punctures can also be discarded at arbitrarily small flat-area cost:
on a fixed disc `|z| < R` about such a mark a differential has the form `b(z) dz²/z`, with `b`
holomorphic. Monotonicity of the circle means of `|b|` bounds its mass on `|z| < u` by `u/R` times
the mass on `|z| < R`."

Neither Mathlib nor Tau Ceti has monotonicity of circle means, so we use the area mean value
instead and obtain the same linear bound with the constant `8`.

**Theorem** (`cuspMass_le`). If `b` is holomorphic near `|z| ≤ R` and `0 < u ≤ R/2`, then
  `∫_{|z|<u} |b|/|z| ≤ (8u/R) ∫_{|z|<R} |b|/|z|`.

**Proof.** For `|z| < R/2`, `|b(z)|` is at most its mean over `ball z (R/2) ⊆ ball 0 R`, so
`|b(z)| ≤ (4/πR²) ∫_{|w|<R} |b| ≤ (4/πR) ∫_{|w|<R} |b|/|w|` (`norm_le_setAverage_norm_ball`).
Finally `∫_{|z|<u} dA/|z| = 2πu` in polar coordinates (`lintegral_ball_inv_norm`).
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- `∫_{|z|<u} dA/|z| = 2πu`. -/
theorem lintegral_ball_inv_norm {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ z in ball (0 : ℂ) u, ENNReal.ofReal (1 / ‖z‖) = ENNReal.ofReal (2 * π * u) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (ball (0 : ℂ) u).indicator (fun z => ENNReal.ofReal (1 / ‖z‖))
        (Complex.polarCoord.symm p) = (Iio u ×ˢ univ : Set (ℝ × ℝ)).indicator 1 p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [show p = (p.1, p.2) from rfl, LiZhongQC.polarCoord_symm_eq_circleMap,
        norm_circleMap_zero, abs_of_pos hp1]
    by_cases hpu : p.1 < u
    · rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact hpu),
        indicator_of_mem (by exact ⟨hpu, mem_univ _⟩), hn, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1.le, mul_one_div_cancel hp1.ne', ENNReal.ofReal_one]
      rfl
    · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact hpu),
        indicator_of_notMem (by exact fun h => hpu h.1), smul_zero]
  have hT : MeasurableSet (polarCoord.target) := polarCoord.open_target.measurableSet
  have hA : MeasurableSet (Iio u ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Iio.prod MeasurableSet.univ
  rw [setLIntegral_congr_fun hT hset, lintegral_indicator_one hA, Measure.restrict_apply hA,
    polarCoord_target,
    show (Iio u ×ˢ univ ∩ Ioi 0 ×ˢ Ioo (-π) π : Set (ℝ × ℝ)) = Ioo 0 u ×ˢ Ioo (-π) π by
      ext p; simp only [mem_inter_iff, mem_prod, mem_Iio, mem_univ, mem_Ioi, mem_Ioo]; tauto]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- **Small flat area near a puncture.** -/
theorem cuspMass_le {b : ℂ → ℂ} {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (huR : u ≤ R / 2)
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ b z) :
    ∫⁻ z in ball (0 : ℂ) u, ENNReal.ofReal (‖b z‖ / ‖z‖) ≤
      ENNReal.ofReal (8 * u / R) * ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖b z‖ / ‖z‖) := by
  set mR := ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖b z‖ / ‖z‖) with hmR
  have hbc : ContinuousOn b (closedBall 0 R) := fun z hz =>
    (hb z hz).continuousAt.continuousWithinAt
  -- `∫_{|w|<R} |b| ≤ R ∫_{|w|<R} |b|/|w|`
  have hlin : ∫⁻ w in ball (0 : ℂ) R, ENNReal.ofReal ‖b w‖ ≤ ENNReal.ofReal R * mR := by
    rw [hmR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_ball ?_
    filter_upwards [(countable_singleton (0 : ℂ)).ae_notMem volume] with w hw0 hw
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
    rw [← ENNReal.ofReal_mul hR.le]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', le_div_iff₀ hn]
    nlinarith [norm_nonneg (b w)]
  -- pointwise bound on `|z| < u`
  set S : ℝ≥0∞ := ENNReal.ofReal (4 / (π * R)) * mR with hS
  have hpt : ∀ z ∈ ball (0 : ℂ) u, ENNReal.ofReal ‖b z‖ ≤ S := by
    intro z hz
    have hzR : ‖z‖ < R / 2 := lt_of_lt_of_le (mem_ball_zero_iff.1 hz) huR
    have hdist : ∀ w : ℂ, dist w z ≤ R / 2 → ‖w‖ < R := fun w hw => by
      have := norm_sub_norm_le w z
      rw [← dist_eq_norm] at this
      linarith
    have hsubC : closedBall z (R / 2) ⊆ closedBall 0 R := fun w hw =>
      mem_closedBall_zero_iff.2 (hdist w hw).le
    have hsubB : ball z (R / 2) ⊆ ball 0 R := fun w hw =>
      mem_ball_zero_iff.2 (hdist w (mem_ball.1 hw).le)
    have hmv := norm_le_setAverage_norm_ball (half_pos hR) fun w hw => hb w (hsubC hw)
    have hint : IntegrableOn (fun w => ‖b w‖) (ball z (R / 2)) volume :=
      ((hbc.mono hsubC).norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    rw [setAverage_eq, smul_eq_mul] at hmv
    have hvol : volume.real (ball z (R / 2)) = π * R ^ 2 / 4 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (half_pos hR).le]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    rw [hvol] at hmv
    have hlint : ENNReal.ofReal (∫ w in ball z (R / 2), ‖b w‖) =
        ∫⁻ w in ball z (R / 2), ENNReal.ofReal ‖b w‖ :=
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun w => norm_nonneg _)
    calc ENNReal.ofReal ‖b z‖
        ≤ ENNReal.ofReal ((π * R ^ 2 / 4)⁻¹ * ∫ w in ball z (R / 2), ‖b w‖) :=
          ENNReal.ofReal_le_ofReal hmv
      _ = ENNReal.ofReal (4 / (π * R ^ 2)) * ∫⁻ w in ball z (R / 2), ENNReal.ofReal ‖b w‖ := by
          rw [ENNReal.ofReal_mul (by positivity), hlint]
          congr 2; field_simp
      _ ≤ ENNReal.ofReal (4 / (π * R ^ 2)) * (ENNReal.ofReal R * mR) := by
          gcongr
          exact (lintegral_mono_set hsubB).trans hlin
      _ = S := by
          rw [hS, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
  -- integrate
  calc ∫⁻ z in ball (0 : ℂ) u, ENNReal.ofReal (‖b z‖ / ‖z‖)
      ≤ ∫⁻ z in ball (0 : ℂ) u, S * ENNReal.ofReal (1 / ‖z‖) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        rw [div_eq_mul_one_div, ENNReal.ofReal_mul (norm_nonneg _)]
        gcongr
        exact hpt z hz
    _ = S * ENNReal.ofReal (2 * π * u) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_ball_inv_norm hu.le]
    _ = ENNReal.ofReal (8 * u / R) * mR := by
        rw [hS, mul_comm (ENNReal.ofReal _) mR, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_comm mR]
        congr 2; field_simp; ring

end Thurston
