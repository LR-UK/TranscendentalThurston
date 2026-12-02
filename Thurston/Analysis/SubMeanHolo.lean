module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-! # The area sub-mean-value inequality for holomorphic functions (stage 6, item 4)

`norm_le_setAverage_norm_ball`: if `b` is holomorphic near `closedBall z₀ R` and `R > 0`, then
  `|b(z₀)| ≤ ⨍_{B(z₀,R)} |b|`.

This is the "mean-value estimate" `sup_{D'} |b_i| ≤ C_D ∫_D |b_i|` used to select a single inverse
branch carrying definite mass (`Cylinder-free-witness…`, equation (3)). Take `C_D` the reciprocal
area of a buffer disc.

**Proof.** Holomorphic functions are harmonic (Mathlib `AnalyticAt.harmonicAt`), so `b(z₀)` is
the average of `b` over the ball (Tau Ceti `HarmonicOnNhd.setAverage_ball_eq`). Then the norm of
an integral is at most the integral of the norm.
-/

open MeasureTheory Metric Set

namespace Thurston

/-- **Area sub-mean-value inequality** for holomorphic functions. -/
theorem norm_le_setAverage_norm_ball {b : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ z ∈ closedBall z₀ R, AnalyticAt ℂ b z) :
    ‖b z₀‖ ≤ ⨍ z in ball z₀ R, ‖b z‖ := by
  have hharm : InnerProductSpace.HarmonicOnNhd b (closedBall z₀ R) := fun z hz =>
    (hb z hz).harmonicAt
  have hmean := hharm.setAverage_ball_eq (μ := (volume : Measure ℂ)) hR
  rw [← hmean, setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

end Thurston
