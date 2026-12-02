module

public import Thurston.Levy.CollarArea

@[expose] public section

/-! # The Laurent error in the actual logarithmic collar coordinate -/

open Complex Metric Set
open scoped Real ENNReal

noncomputable section

namespace Thurston

/-- Replace the Cauchy kernels by geometric decay on the part of a round
annulus separated from both ends by a fixed logarithmic distance. -/
theorem norm_sub_collar_mean_le_of_ratio_bounds
    {f : ℂ → ℂ} {r R M ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : ε < 1)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z)
    (hM : ∀ ζ : ℂ, (‖ζ‖ = r ∨ ‖ζ‖ = R) → ‖f ζ‖ ≤ M) {z : ℂ}
    (hz₁ : r < ‖z‖) (hz₂ : ‖z‖ < R) (h₁ : r / ‖z‖ ≤ ε) (h₂ : ‖z‖ / R ≤ ε) :
    ‖f z - (2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ‖ ≤
      M / (1 - ε) * (r / ‖z‖ + ‖z‖ / R) := by
  have hz := hr.trans hz₁
  have hR := hz.trans hz₂
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hM (r : ℂ) (Or.inl (by simp [Complex.norm_real, Real.norm_of_nonneg hr.le])))
  have he₁ : r / (‖z‖ - r) = (r / ‖z‖) / (1 - r / ‖z‖) := by field_simp
  have he₂ : ‖z‖ / (R - ‖z‖) = (‖z‖ / R) / (1 - ‖z‖ / R) := by field_simp
  have hb₁ : (r / ‖z‖) / (1 - r / ‖z‖) ≤ (r / ‖z‖) / (1 - ε) :=
    div_le_div_of_nonneg_left (div_nonneg hr.le hz.le) (sub_pos.2 hε) (by linarith)
  have hb₂ : (‖z‖ / R) / (1 - ‖z‖ / R) ≤ (‖z‖ / R) / (1 - ε) :=
    div_le_div_of_nonneg_left (div_nonneg hz.le hR.le) (sub_pos.2 hε) (by linarith)
  refine (norm_sub_mean_le_annulus hr hrR hc hd hM hz₁ hz₂).trans ?_
  rw [he₁, he₂]
  calc M * ((‖z‖ / R) / (1 - ‖z‖ / R) + (r / ‖z‖) / (1 - r / ‖z‖))
      ≤ M * ((‖z‖ / R) / (1 - ε) + (r / ‖z‖) / (1 - ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb₂ hb₁) hM₀
    _ = _ := by ring

/-- In the coordinate `z = exp w` on `0 < re w < L`, the Laurent remainder
is bounded by the two exponential decays from the ends, with a constant
depending only on the common end bound. -/
theorem norm_sub_collar_mean_le_logarithmic
    {f : ℂ → ℂ} {L M : ℝ} (hL : 0 < L)
    (hc : ContinuousOn f (closedBall 0 (Real.exp L) \ ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) (Real.exp L) \ closedBall 0 1, DifferentiableAt ℂ f z)
    (hM : ∀ ζ : ℂ, (‖ζ‖ = 1 ∨ ‖ζ‖ = Real.exp L) → ‖f ζ‖ ≤ M)
    {w : ℂ} (hw₁ : 1 ≤ w.re) (hw₂ : 1 ≤ L - w.re) :
    ‖f (exp w) - (2 * π * I)⁻¹ * ∮ ζ in C(0, Real.exp L), ζ⁻¹ * f ζ‖ ≤
      M / (1 - Real.exp (-1)) * (Real.exp (-w.re) + Real.exp (-(L - w.re))) := by
  have hε : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h₁ : 1 / ‖exp w‖ = Real.exp (-w.re) := by
    rw [norm_exp, Real.exp_neg, one_div]
  have h₂ : ‖exp w‖ / Real.exp L = Real.exp (-(L - w.re)) := by
    rw [norm_exp, ← Real.exp_sub]
    congr 1
    ring
  have ha : 1 < ‖exp w‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.2 (by linarith)
  have hb : ‖exp w‖ < Real.exp L := by rw [norm_exp]; exact Real.exp_lt_exp.2 (by linarith)
  have h₁' : 1 / ‖exp w‖ ≤ Real.exp (-1) := by rw [h₁]; exact Real.exp_le_exp.2 (by linarith)
  have h₂' : ‖exp w‖ / Real.exp L ≤ Real.exp (-1) := by rw [h₂]; exact Real.exp_le_exp.2 (by linarith)
  have h := norm_sub_collar_mean_le_of_ratio_bounds one_pos (Real.one_lt_exp_iff.2 hL) hε
    hc hd hM ha hb h₁' h₂'
  rwa [h₁, h₂] at h

end Thurston
