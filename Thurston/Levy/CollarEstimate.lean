module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Complex.Laurent.Basic

@[expose] public section

/-! # The collar estimate in `thm:levy` (Option 3, Stage 7.3)

In a plumbing collar `0 < u < L`, `v ∈ ℝ/2πℤ`, write `q_t = φ(w) dw²` with `w = u + iv`. In the
variable `ζ = e^w` the coefficient `Φ(ζ) = φ(log ζ)` is holomorphic on the round annulus
`1 < |ζ| < e^L`. The manuscript asserts that, with `a` the constant Laurent coefficient,
  `|φ(w) - a| ≤ B (e^{-u} + e^{-(L-u)})   (1 ≤ u ≤ L - 1)`,
"since coefficients of the modes decreasing from either end are bounded there by the circle mean
formula, and summation gives the first estimate".

**Theorem** (`norm_sub_mean_le_annulus`). Let `f` be continuous on the closed annulus
`r ≤ |ζ| ≤ R` and holomorphic inside, with `|f| ≤ M` on both boundary circles. Let `a` be its
circle mean `(2πi)^{-1} ∮_{|ζ|=R} ζ^{-1} f(ζ) dζ`, the constant Laurent coefficient; it is the same
on every circle (`circleMean_eq`). Then for `r < |z| < R`
  `|f(z) - a| ≤ M (|z|/(R - |z|) + r/(|z| - r))`.
With `r = 1`, `R = e^L`, `|z| = e^u`, the right-hand side is
`M (1/(e^{L-u} - 1) + 1/(e^u - 1)) ≤ M/(1 - e^{-1}) · (e^{-(L-u)} + e^{-u})` for `1 ≤ u ≤ L - 1`.
This is the manuscript's estimate with `B = M/(1 - e^{-1})`.

**Proof.** The two-circle Cauchy formula (`two_pi_I_mul_eq_annulus`, from Tau Ceti's
`two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable`) writes `2πi f(z)` as the difference of the Cauchy integrals over
the two circles. Subtracting the mean from the outer integral leaves the kernel
`z/(ζ(ζ - z))`. Both integrals are then bounded directly.
-/

open Complex Metric Set
open scoped Real

noncomputable section

namespace Thurston

variable {f : ℂ → ℂ} {r R : ℝ}

theorem mem_annulus_of_norm {z : ℂ} (hz1 : r < ‖z‖) (hz2 : ‖z‖ < R) :
    z ∈ ball (0 : ℂ) R \ closedBall 0 r :=
  ⟨mem_ball_zero_iff.2 hz2, fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz1)⟩

theorem sphere_subset_annulus {ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ R) :
    sphere (0 : ℂ) ρ ⊆ closedBall 0 R \ ball 0 r := fun ζ hζ => by
  rw [mem_sphere_zero_iff_norm] at hζ
  exact ⟨mem_closedBall_zero_iff.2 (hζ ▸ h2), fun h => absurd (mem_ball_zero_iff.1 h) (by
    rw [hζ]; exact not_lt.2 h1)⟩

/-- **The two-circle Cauchy formula** on an annulus. -/
theorem two_pi_I_mul_eq_annulus (h0 : 0 < r) (hrR : r < R)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z) {z : ℂ}
    (hz1 : r < ‖z‖) (hz2 : ‖z‖ < R) :
    (2 * π * I) * f z =
      (∮ ζ in C(0, R), (ζ - z)⁻¹ * f ζ) - ∮ ζ in C(0, r), (ζ - z)⁻¹ * f ζ := by
  have h := TauCeti.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
    (c := 0) (w := z) h0 countable_empty (mem_annulus_of_norm hz1 hz2) hc
    (fun x hx => hd x hx.1)
  simp only [smul_eq_mul] at h
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← h, ← mul_assoc, mul_inv_cancel₀ h2πI, one_mul]

/-- The circle mean is the same on every circle of the annulus. -/
theorem circleMean_eq (h0 : 0 < r) {ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ R)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z) :
    (∮ ζ in C(0, R), ζ⁻¹ * f ζ) = ∮ ζ in C(0, ρ), ζ⁻¹ * f ζ := by
  have h := circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) (h0.trans_le h1) h2 countable_empty
    (hc.mono fun ζ hζ => ⟨hζ.1, fun h => hζ.2 (ball_subset_ball h1 h)⟩)
    (fun ζ hζ => hd ζ ⟨hζ.1.1, fun h => hζ.1.2 (closedBall_subset_closedBall h1 h)⟩)
  simpa [smul_eq_mul] using h

/-- **The collar estimate.** -/
theorem norm_sub_mean_le_annulus (h0 : 0 < r) (hrR : r < R)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f z) {M : ℝ}
    (hM : ∀ ζ : ℂ, (‖ζ‖ = r ∨ ‖ζ‖ = R) → ‖f ζ‖ ≤ M) {z : ℂ} (hz1 : r < ‖z‖) (hz2 : ‖z‖ < R) :
    ‖f z - (2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ‖ ≤
      M * (‖z‖ / (R - ‖z‖) + r / (‖z‖ - r)) := by
  have hR0 : 0 < R := h0.trans hrR
  have hzpos : 0 < ‖z‖ := h0.trans hz1
  have hcauchy := two_pi_I_mul_eq_annulus h0 hrR hc hd hz1 hz2
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  -- integrability on the outer circle
  have hfR : ContinuousOn f (sphere 0 R) := hc.mono (sphere_subset_annulus hrR.le le_rfl)
  have hfr : ContinuousOn f (sphere 0 r) := hc.mono (sphere_subset_annulus le_rfl hrR.le)
  have hinvR : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 R) :=
    ContinuousOn.inv₀ (f := fun ζ : ℂ => ζ - z) (by fun_prop) fun ζ hζ =>
      sub_ne_zero.2 (by rintro rfl; exact hz2.ne (mem_sphere_zero_iff_norm.1 hζ))
  have hinv0 : ContinuousOn (fun ζ : ℂ => ζ⁻¹) (sphere 0 R) :=
    ContinuousOn.inv₀ (f := fun ζ : ℂ => ζ) (by fun_prop) fun ζ hζ h => by
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hζ; exact hR0.ne hζ
  have hI1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ * f ζ) 0 R :=
    (hinvR.mul hfR).circleIntegrable hR0.le
  have hI2 : CircleIntegrable (fun ζ => ζ⁻¹ * f ζ) 0 R :=
    (hinv0.mul hfR).circleIntegrable hR0.le
  set IR := ∮ ζ in C(0, R), ((ζ - z)⁻¹ - ζ⁻¹) * f ζ with hIR
  set Ir := ∮ ζ in C(0, r), (ζ - z)⁻¹ * f ζ with hIr
  have hsplit : IR = (∮ ζ in C(0, R), (ζ - z)⁻¹ * f ζ) - ∮ ζ in C(0, R), ζ⁻¹ * f ζ := by
    have hs := circleIntegral.integral_sub hI1 hI2
    rw [← hs, hIR]
    exact circleIntegral.integral_congr hR0.le fun ζ _ => by ring
  have h2 : (2 * π * I)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ h2πI
  have hkey : f z - (2 * π * I)⁻¹ * ∮ ζ in C(0, R), ζ⁻¹ * f ζ = (2 * π * I)⁻¹ * (IR - Ir) := by
    rw [hsplit]
    linear_combination (2 * π * I)⁻¹ * hcauchy - f z * h2
  -- bounds on the two circles
  have hbR : ‖IR‖ ≤ 2 * π * R * (‖z‖ * M / (R * (R - ‖z‖))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun ζ hζ => ?_
    have hζn : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζn; linarith
    have hd' : R - ‖z‖ ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le ζ z; linarith
    have hpos : 0 < R - ‖z‖ := by linarith
    have hζz : ζ - z ≠ 0 := by
      intro h; rw [h, norm_zero] at hd'; linarith
    have e : (ζ - z)⁻¹ - ζ⁻¹ = z / (ζ * (ζ - z)) := by field_simp; ring
    rw [e, norm_mul, norm_div, norm_mul, hζn]
    have hM0 := hM ζ (Or.inr hζn)
    have hMn : 0 ≤ M := (norm_nonneg _).trans hM0
    calc ‖z‖ / (R * ‖ζ - z‖) * ‖f ζ‖ ≤ ‖z‖ / (R * (R - ‖z‖)) * M := by
          gcongr
      _ = ‖z‖ * M / (R * (R - ‖z‖)) := by ring
  have hbr : ‖Ir‖ ≤ 2 * π * r * (M / (‖z‖ - r)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const h0.le fun ζ hζ => ?_
    have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.1 hζ
    have hd' : ‖z‖ - r ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le z ζ; rw [norm_sub_rev] at this; linarith
    have hpos : 0 < ‖z‖ - r := by linarith
    have hM0 := hM ζ (Or.inl hζn)
    rw [norm_mul, norm_inv]
    calc ‖ζ - z‖⁻¹ * ‖f ζ‖ ≤ (‖z‖ - r)⁻¹ * M := by gcongr
      _ = M / (‖z‖ - r) := by ring
  rw [hkey, norm_mul, norm_inv]
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn]
  have hsum : ‖IR - Ir‖ ≤ 2 * π * R * (‖z‖ * M / (R * (R - ‖z‖))) + 2 * π * r * (M / (‖z‖ - r)) :=
    (norm_sub_le _ _).trans (add_le_add hbR hbr)
  have hpos1 : 0 < R - ‖z‖ := by linarith
  have hpos2 : 0 < ‖z‖ - r := by linarith
  have e : (2 * π)⁻¹ * (2 * π * R * (‖z‖ * M / (R * (R - ‖z‖))) + 2 * π * r * (M / (‖z‖ - r))) =
      M * (‖z‖ / (R - ‖z‖) + r / (‖z‖ - r)) := by
    field_simp
  calc (2 * π)⁻¹ * ‖IR - Ir‖
      ≤ (2 * π)⁻¹ * (2 * π * R * (‖z‖ * M / (R * (R - ‖z‖))) + 2 * π * r * (M / (‖z‖ - r))) := by
        gcongr
    _ = _ := e

end Thurston
