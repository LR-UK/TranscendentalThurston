module

public import Thurston.Analysis.AngularChartDefect
public import LiZhongQC.Ch02.S13_Representation

@[expose] public section

/-! # The actual chart maps have the sharp relative quasiconformal factor -/

open Set Filter MeasureTheory Complex LiZhongQC
open scoped ComplexConjugate

noncomputable section

namespace Thurston

/-- The real stretch has its two standard complex-linear and antilinear
coefficients. -/
theorem rayStretchLinear_apply_wirtinger (u : ℝ) (z : ℂ) :
    rayStretchLinear u z = (((Real.exp u + Real.exp (-u)) / 2 : ℝ) : ℂ) * z +
      (((Real.exp u - Real.exp (-u)) / 2 : ℝ) : ℂ) * conj z := by
  rw [rayStretchLinear_eq_unstretchCLM, unstretchCLM_apply]
  apply Complex.ext <;>
    simp only [unstretch_re, unstretch_im, add_re, add_im, re_ofReal_mul, im_ofReal_mul, conj_re, conj_im] <;> ring

/-- A representative of the relative stretch in any conformal charts
satisfies the exact sharp dilatation relation. -/
theorem dilatation_eq_of_fderiv_chartStretch {g : ℂ → ℂ} {z : ℂ} {u : ℝ} (hu : 0 ≤ u)
    {c d : ℂ} (hD : fderiv ℝ g z =
      (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear u).comp (ContinuousLinearMap.mul ℝ ℂ c))) :
    ‖dz g z‖ + ‖dzbar g z‖ =
      Real.exp (2 * u) * (‖dz g z‖ - ‖dzbar g z‖) := by
  let H := (Real.exp u + Real.exp (-u)) / 2
  let L := (Real.exp u - Real.exp (-u)) / 2
  let A := d * (H : ℂ) * c
  let B := d * (L : ℂ) * conj c
  have e (v : ℂ) : fderiv ℝ g z v = A * v + B * conj v := by
    rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', rayStretchLinear_apply_wirtinger,
      map_mul]
    dsimp only [A, B, H, L]
    ring
  have h₁ := e 1
  have hI := e I
  simp only [mul_one, map_one] at h₁
  simp only [conj_I, mul_neg] at hI
  have hd : dz g z = A := by
    rw [dz, h₁, hI]
    linear_combination ((B - A) / 2) * I_sq
  have hb : dzbar g z = B := by
    rw [dzbar, h₁, hI]
    linear_combination ((A - B) / 2) * I_sq
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hL : 0 ≤ L :=
    div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by norm_num)
  have he : Real.exp (2 * u) * Real.exp (-u) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hd, hb]
  simp only [A, B, norm_mul, norm_conj, Complex.norm_real, Real.norm_of_nonneg hH, Real.norm_of_nonneg hL]
  dsimp only [H, L]
  linear_combination - (‖d‖ * ‖c‖) * he

/-- The ordinary quasiconformality of the relative chart map gives ACL.
The regular stretch and the exterior conformal estimates sharpen its
quasiconformal factor to the exponential of the time difference. -/
theorem isKQC_of_ae_rayStretch_and_exterior {g : ℂ → ℂ} {U V : Set ℂ} {K u : ℝ}
    (hg : IsKQC g U K) (hu : 0 ≤ u)
    (hreg : ∀ᵐ z ∂volume.restrict U, z ∈ V → ∃ c d : ℂ,
      fderiv ℝ g z = (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear u).comp (ContinuousLinearMap.mul ℝ ℂ c)))
    (hext : ∀ᵐ z ∂volume.restrict U, z ∉ V → dzbar g z = 0) :
    IsKQC g U (Real.exp (2 * u)) := by
  have hK : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by positivity)
  refine (thm10_1_isKQC_iff hg.1 hK hg.2.2.1).2 ⟨thm9_1_isACL hg, ?_⟩
  filter_upwards [hreg, hext] with z h₁ h₂
  by_cases hz : z ∈ V
  · obtain ⟨c, d, hD⟩ := h₁ hz
    exact (dilatation_eq_of_fderiv_chartStretch hu hD).le
  · rw [h₂ hz, norm_zero, add_zero, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) hK

end Thurston
