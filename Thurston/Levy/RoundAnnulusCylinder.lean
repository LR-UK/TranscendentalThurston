module

public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # The explicit regular cylinder of a round annular coefficient -/

open Set Filter Metric Function Topology Complex LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The diagonal pullback coefficient determines the local
natural-coordinate equation throughout the strip. -/
theorem isVerticalCylinderChart_of_pbQD_diagonal
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {F : ℂ → X} {w : ℝ}
    (hF : ∀ z ∈ flatStrip w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z)
    (hQ : ∀ z ∈ flatStrip w, pbQD q F z z = -1) :
    IsVerticalCylinderChart q F w := by
  intro z hz
  have hc := (hF z hz).continuousAt
  have hNear := (isOpen_flatStrip w).mem_nhds hz
  have hAt : ∀ᶠ u in 𝓝 z, F u ∈ (chartAt ℂ (F z)).source :=
    hc.eventually ((chartAt ℂ (F z)).open_source.mem_nhds (mem_chart_source ℂ (F z)))
  refine ⟨hc, analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
  · filter_upwards [hNear, hAt] with u hu huC
    exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (F z)) huC).comp u (hF u hu)).differentiableAt
  · filter_upwards [hNear, hAt] with u hu huC
    rw [← pbQD_diagonal_in_chart hq (hF u hu) (F z) huC]
    exact hQ u hu

/-- If a conformal annulus has coefficient c/z² with c positive,
the exponential parameter gives its regular flat cylinder. Every
positive-real radial point of the annulus lies in the strip image. -/
theorem exists_flatCylinder_of_round_annulus_coefficient
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r R c : ℝ}
    (hr : 0 < r) (hR : r < R) (hc : 0 < c) {e : ℂ → X}
    (he : ∀ z ∈ annulus r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (annulus r R))
    (hCoef : ∀ z ∈ annulus r R, z ^ 2 * pbQD q e z z = (c : ℂ)) :
    ∃ D : FlatCylChart q, ∀ a ∈ Ioo r R, e (a : ℂ) ∈ D.annulus.image := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hsSq : s ^ 2 = c := Real.sq_sqrt hc.le
  have hsZ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hR0 : 0 < R := hr.trans hR
  have hRZ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0.ne'
  let a : ℂ := I / (s : ℂ)
  have ha : a ≠ 0 := div_ne_zero Complex.I_ne_zero hsZ
  let W := s * (Real.log R - Real.log r)
  let L := 2 * Real.pi * s
  have hW : 0 < W := mul_pos hs (sub_pos.2 (Real.log_lt_log hr hR))
  have hL : 0 < L := mul_pos Real.two_pi_pos hs
  let H (z : ℂ) := (R : ℂ) * Complex.exp (a * z)
  have hH0 (z : ℂ) : H z ≠ 0 := mul_ne_zero hRZ (Complex.exp_ne_zero _)
  have hNorm (z : ℂ) : ‖H z‖ = R * Real.exp (-z.im / s) := by
    have hRe : (a * z).re = -z.im / s := by
      have hh : a * z = (I * z) / (s : ℂ) := by dsimp [a]; ring
      rw [hh, Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    simp only [H, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, Complex.norm_exp, hRe]
  have hRexp : R * Real.exp (-(Real.log R - Real.log r)) = r := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hr, Real.exp_log hR0]
    field_simp
  have hMaps (z : ℂ) (hz : z ∈ flatStrip W) : H z ∈ annulus r R := by
    have hz' : 0 < z.im ∧ z.im < W := hz
    change r < ‖H z‖ ∧ ‖H z‖ < R
    rw [hNorm]
    refine ⟨?_, ?_⟩
    · rw [← hRexp]
      apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 _) hR0
      have hh : z.im / s < Real.log R - Real.log r := (div_lt_iff₀ hs).2 (by simpa [W, mul_comm] using hz'.2)
      rw [neg_div]
      exact neg_lt_neg hh
    · have hh := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hz'.1) hs)) hR0
      simpa only [mul_one] using hh
  have hHd (z : ℂ) : HasDerivAt H (a * H z) z := by
    have hh := ((Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)).const_mul (R : ℂ)
    convert hh using 1 <;> simp [H] <;> ring
  have hPeriod : a * (L : ℂ) = 2 * (Real.pi : ℂ) * I := by
    dsimp [a, L]
    push_cast
    field_simp
    <;> ring
  have hPer (z : ℂ) : H (z + (L : ℂ)) = H z := by
    simp only [H, mul_add, hPeriod, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hInj (z w : ℂ) (hz : z ∈ flatStrip W) (hw : w ∈ flatStrip W)
      (hEq : e (H z) = e (H w)) : ∃ n : ℤ, w = z + n * (L : ℂ) := by
    have h := mul_left_cancel₀ hRZ (hei (hMaps z hz) (hMaps w hw) hEq).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, mul_left_cancel₀ ha ?_⟩
    calc a * w = a * z + n * (2 * (Real.pi : ℂ) * I) := hn
      _ = a * (z + n * (L : ℂ)) := by rw [← hPeriod]; ring
  have hDiag (z : ℂ) (hz : z ∈ flatStrip W) : pbQD q (e ∘ H) z z = -1 := by
    have h := pbQD_diagonal_comp_eq_liftQD hq (hHd z).differentiableAt.mdifferentiableAt
      (he _ (hMaps z hz)) (H z) (mem_chart_source ℂ (H z))
    have hLift : liftQD q e (H z) (H z) = pbQD q e (H z) (H z) := by
      simp [liftQD, pbQD, pbLocal, chartAt_complex, Function.comp_def]
    have hDiv : pbQD q e (H z) (H z) = (c : ℂ) / (H z) ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 (hH0 z))).2
        ((mul_comm _ _).trans (hCoef _ (hMaps z hz)))
    have hsSqC : (s : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast hsSq
    have hPB : pbQD q (e ∘ H) z z = ((c : ℂ) / (H z) ^ 2) * (a * H z) ^ 2 := by
      simpa [chartAt_complex, hLift, hDiv, (hHd z).deriv] using h
    calc
      _ = ((c : ℂ) / (H z) ^ 2) * (a * H z) ^ 2 := hPB
      _ = (c : ℂ) * a ^ 2 := by
        field_simp [hH0 z]
        <;> ring
      _ = -1 := by
        dsimp only [a]
        rw [div_pow, Complex.I_sq, hsSqC, neg_div, mul_neg, ← mul_div_assoc, mul_one,
          div_self (Complex.ofReal_ne_zero.2 hc.ne')]
  let D : FlatCylChart q :=
    ⟨e ∘ H, W, L, hW, hL, fun z _ => congrArg e (hPer z), fun z hz w hw => hInj z w hz hw,
      isVerticalCylinderChart_of_pbQD_diagonal hq
        (fun z hz => (he _ (hMaps z hz)).comp z (hHd z).differentiableAt.mdifferentiableAt) hDiag⟩
  refine ⟨D, fun t ht => ?_⟩
  let z : ℂ := ((s * (Real.log R - Real.log t) : ℝ) : ℂ) * I
  have ht0 : 0 < t := hr.trans ht.1
  have hz : z ∈ flatStrip W := by
    change 0 < z.im ∧ z.im < W
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero]
    refine ⟨mul_pos hs (sub_pos.2 (Real.log_lt_log ht0 ht.2)), ?_⟩
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.log_lt_log hr ht.1) _) hs
  have hez : a * z = ((Real.log t - Real.log R : ℝ) : ℂ) := by
    dsimp [a, z]
    push_cast
    field_simp [hsZ]
    simp only [Complex.I_sq]
    ring
  have hHz : H z = (t : ℂ) := by
    simp only [H, hez, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Real.exp_sub, Real.exp_log ht0, Real.exp_log hR0]
    field_simp
  rw [D.image_annulus]
  exact ⟨z, hz, congrArg e hHz⟩

end Thurston

