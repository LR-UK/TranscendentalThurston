module

public import TauCeti.Analysis.Calculus.Deriv.InjOn
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Near-identity holomorphic maps (`thm:levy`, the case `δ > 0`; Option 3, Stage 7.3)

Manuscript: on the strip `3 log L < u < L - 3 log L` the square root of `φ/a` has a primitive
`F` whose "derivative differs from `1` by `O(L^{-2})`. Integration on line segments proves
injectivity on the convex strip. After translation the primitive differs from the identity by
`O(L^{-1})` on a fundamental rectangle … Its image contains the straight strip trimmed by one
further unit at either end: a circle of radius `1` about any point of the smaller strip maps with
winding number one about that point."

Three generic facts about a holomorphic `F` with `F' ≈ 1` on a convex open set, all from existing
results:
* `injOn_of_norm_deriv_sub_one_lt`: if `‖F' - 1‖ < 1`, then `F` is injective (Tau Ceti's
  Noshiro–Warschawski criterion `Convex.injOn_of_re_mul_deriv_pos`).
* `norm_sub_sub_le_of_norm_deriv_sub_one_le`: if `‖F' - 1‖ ≤ ε`, then
  `‖F w - F w₀ - (w - w₀)‖ ≤ ε ‖w - w₀‖` (Mathlib's mean-value inequality).
* `exists_eq_of_norm_sub_lt`: if `‖F z - z - c‖ < r` on the circle `|z - p| = r`, then `F` takes
  the value `p + c` inside (Tau Ceti's Rouché theorem, `rouche_exists_eq_zero_iff`). This is the
  winding-number step.
-/

open Set Metric Complex

noncomputable section

namespace Thurston

/-- **Injectivity of a near-identity map** on a convex set. -/
theorem injOn_of_norm_deriv_sub_one_lt {U : Set ℂ} (hU : Convex ℝ U) {F : ℂ → ℂ}
    (h : ∀ z ∈ U, ‖deriv F z - 1‖ < 1) : InjOn F U :=
  hU.injOn_of_re_mul_deriv_pos 1 fun z hz => by
    have hre : |(deriv F z - 1).re| < 1 := (abs_re_le_norm _).trans_lt (h z hz)
    rw [sub_re, one_re] at hre
    rw [one_mul]
    show 0 < (deriv F z).re
    linarith [(abs_lt.1 hre).1]

/-- **Displacement of a near-identity map.** -/
theorem norm_sub_sub_le_of_norm_deriv_sub_one_le {U : Set ℂ} (hU : Convex ℝ U) (hUo : IsOpen U)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F U) {ε : ℝ} (h : ∀ z ∈ U, ‖deriv F z - 1‖ ≤ ε)
    {w w₀ : ℂ} (hw : w ∈ U) (hw₀ : w₀ ∈ U) :
    ‖F w - F w₀ - (w - w₀)‖ ≤ ε * ‖w - w₀‖ := by
  have hdiff : ∀ z ∈ U, DifferentiableAt ℂ (fun z => F z - z) z := fun z hz =>
    ((hd z hz).differentiableAt (hUo.mem_nhds hz)).sub differentiableAt_id
  have hbound : ∀ z ∈ U, ‖deriv (fun z => F z - z) z‖ ≤ ε := fun z hz => by
    have hD : HasDerivAt (fun z => F z - z) (deriv F z - 1) z :=
      ((hd z hz).differentiableAt (hUo.mem_nhds hz)).hasDerivAt.sub (hasDerivAt_id z)
    rw [hD.deriv]
    exact h z hz
  have := hU.norm_image_sub_le_of_norm_deriv_le hdiff hbound hw₀ hw
  calc ‖F w - F w₀ - (w - w₀)‖ = ‖(F w - w) - (F w₀ - w₀)‖ := by ring_nf
    _ ≤ ε * ‖w - w₀‖ := this

/-- **Covering by a near-identity map** (winding number one, via Rouché). -/
theorem exists_eq_of_norm_sub_lt {F : ℂ → ℂ} {p c : ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall p r)) (h : ∀ z ∈ sphere p r, ‖F z - z - c‖ < r)
    (hr : 0 < r) : ∃ z ∈ ball p r, F z = p + c := by
  have hf : AnalyticOnNhd ℂ (fun z => z - p) (closedBall p r) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hg : AnalyticOnNhd ℂ (fun z => F z - (p + c)) (closedBall p r) :=
    hF.sub analyticOnNhd_const
  have hs : ∀ z ∈ sphere p r, ‖(z - p) - (F z - (p + c))‖ < ‖z - p‖ := fun z hz => by
    rw [mem_sphere_iff_norm.1 hz,
      show (z - p) - (F z - (p + c)) = -(F z - z - c) by ring, norm_neg]
    exact h z hz
  obtain ⟨z, hz, hz0⟩ := (TauCeti.rouche_exists_eq_zero_iff hf hg hs).1
    ⟨p, mem_ball_self hr, sub_self p⟩
  exact ⟨z, hz, sub_eq_zero.1 hz0⟩

end Thurston
