module

public import Thurston.MS.HarnackShrink
public import DouadyEarle.Basic

@[expose] public section

/-! # Boundary limits from a cusp are fixed by the cusp's deck element (first-kind step, planar)

Let `ι` be holomorphic on the half-plane `{Re ζ < σ}` with values in the unit disc, and assume
`ι (ζ + 2πi) = γ (ι ζ)` for a map `γ` continuous on the closed disc. For a puncture `a` of
`X = S ∖ A`, `ι` is a lift of `exp` composed with a chart around `a`, and `γ` is the deck element
of the loop around `a`.

If `ι (ζ_n) → ξ` on the unit circle with `Re ζ_n ≤ s₀ < σ`, then `γ ξ = ξ`
(`isFixedPt_of_tendsto_cusp`). With `γ ≠ id` a disc automorphism, a cusp region can therefore
not contain a whole lens `Δ ∩ ball ξ₀ ε` at the circle (`false_of_lens_subset_cusp`). That is the
"first kind" input of the ideal-boundary step.

**Proof.** Harnack (`norm_le_of_harnack`) applied to `u ↦ ι (ζ + ρ u) - ξ`, which is bounded by 2
and has no zeros, gives `‖ι (ζ + v) - ξ‖ ≤ 2 (‖ι ζ - ξ‖ / 2) ^ (1/3)` for `‖v‖ ≤ ρ/2`. Finitely
many such steps reach `ζ + 2πi`. So `γ (ι ζ_n) = ι (ζ_n + 2πi) → ξ`, while `γ (ι ζ_n) → γ ξ`.
-/

open Set Metric Filter Topology Complex Real

namespace Thurston.MS

section Cusp

variable {ι : ℂ → ℂ} {σ : ℝ} (hι : DifferentiableOn ℂ ι {ζ | ζ.re < σ})
  (hιΔ : ∀ ζ : ℂ, ζ.re < σ → ‖ι ζ‖ < 1)
include hι hιΔ

/-- One Harnack step along the half-plane. -/
theorem norm_sub_le_of_shift {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ζ v : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hζ : ζ.re + ρ ≤ σ) (hv : ‖v‖ ≤ ρ / 2) :
    ‖ι (ζ + v) - ξ‖ ≤ 2 * (‖ι ζ - ξ‖ / 2) ^ ((1 : ℝ) / 3) := by
  set f : ℂ → ℂ := fun u => ι (ζ + (ρ : ℂ) * u) - ξ with hfdef
  have hmaps : MapsTo (fun u : ℂ => ζ + (ρ : ℂ) * u) (ball 0 1) {ζ' : ℂ | ζ'.re < σ} := by
    intro u hu
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
    have hre : u.re < 1 := (Complex.re_le_norm u).trans_lt hu1
    simp only [mem_setOf_eq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hf : DifferentiableOn ℂ f (ball 0 1) :=
    (hι.comp (by fun_prop) hmaps).sub_const ξ
  have hne : ∀ u ∈ ball (0 : ℂ) 1, f u ≠ 0 := by
    intro u hu h0
    have h1 := hιΔ _ (hmaps hu)
    rw [sub_eq_zero.1 h0, hξ] at h1
    exact lt_irrefl _ h1
  have hB : ∀ u ∈ ball (0 : ℂ) 1, ‖f u‖ ≤ 2 := by
    intro u hu
    have h1 := hιΔ _ (hmaps hu)
    calc ‖f u‖ ≤ ‖ι (ζ + (ρ : ℂ) * u)‖ + ‖ξ‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [hξ]; linarith
  have hρC : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hz : ‖v / (ρ : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
    linarith
  have key := norm_le_of_harnack hf hne hB (by norm_num : (1 : ℝ) / 2 < 1) hz
  have hfv : f (v / (ρ : ℂ)) = ι (ζ + v) - ξ := by
    simp only [hfdef]
    rw [mul_div_cancel₀ v hρC]
  have hf0 : f 0 = ι ζ - ξ := by simp [hfdef]
  have hexp : ((1 : ℝ) - 1 / 2) / (1 + 1 / 2) = 1 / 3 := by norm_num
  rwa [hfv, hf0, hexp] at key

/-- Bounded vertical shifts preserve boundary limits. -/
theorem tendsto_add_two_pi_I_of_tendsto {s₀ : ℝ} (hs : s₀ < σ) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    {ζ : ℕ → ℂ} (hζ : ∀ n, (ζ n).re ≤ s₀) (hlim : Tendsto (fun n => ι (ζ n)) atTop (𝓝 ξ)) :
    Tendsto (fun n => ι (ζ n + 2 * π * I)) atTop (𝓝 ξ) := by
  set ρ := σ - s₀ with hρdef
  have hρ : 0 < ρ := sub_pos.2 hs
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * π / ρ)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  set v : ℂ := 2 * π * I / k with hvdef
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have hvre : v.re = 0 := by
    simp [hvdef, div_re, mul_re, mul_im]
  have hvn : ‖v‖ ≤ ρ / 2 := by
    have : ‖v‖ = 2 * π / k := by
      rw [hvdef, norm_div, norm_mul, norm_mul, norm_I, Complex.norm_natCast]
      simp [abs_of_pos Real.pi_pos]
    rw [this, div_le_iff₀ hkpos]
    rw [div_lt_iff₀ hρ] at hk
    linarith
  -- `Φ x = 2 (x / 2) ^ (1/3)` tends to `0` at `0`
  have hΦ : ∀ {x : ℕ → ℝ}, Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => 2 * (x n / 2) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    intro x hx
    have h1 : Tendsto (fun n => x n / 2) atTop (𝓝 0) := by simpa using hx.div_const 2
    have h2 := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))).tendsto.comp h1
    rw [Real.zero_rpow (by norm_num)] at h2
    simpa using h2.const_mul 2
  have hstep : ∀ j : ℕ, Tendsto (fun n => ι (ζ n + (j : ℂ) * v)) atTop (𝓝 ξ) := by
    intro j
    induction j with
    | zero => simpa using hlim
    | succ j ih =>
      rw [tendsto_iff_norm_sub_tendsto_zero] at ih ⊢
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (hΦ ih)
      have hre : (ζ n + (j : ℂ) * v).re + ρ ≤ σ := by
        simp only [add_re, mul_re, natCast_re, natCast_im, hvre, zero_mul, mul_zero, sub_zero,
          add_zero]
        linarith [hζ n]
      have := norm_sub_le_of_shift hι hιΔ hξ hρ hre hvn
      have heq : ζ n + ((j + 1 : ℕ) : ℂ) * v = ζ n + (j : ℂ) * v + v := by
        push_cast; ring
      rw [heq]
      exact this
  have hfin : ∀ n, ζ n + (k : ℂ) * v = ζ n + 2 * π * I := fun n => by
    rw [hvdef, mul_div_cancel₀ _ hkC]
  simpa only [hfin] using hstep k

/-- **Boundary limits from a cusp are fixed by its deck element.** -/
theorem isFixedPt_of_tendsto_cusp {γ : ℂ → ℂ} (hγ : ContinuousOn γ (closedBall 0 1))
    (hιγ : ∀ ζ : ℂ, ζ.re < σ → ι (ζ + 2 * π * I) = γ (ι ζ)) {s₀ : ℝ} (hs : s₀ < σ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ζ : ℕ → ℂ} (hζ : ∀ n, (ζ n).re ≤ s₀)
    (hlim : Tendsto (fun n => ι (ζ n)) atTop (𝓝 ξ)) : γ ξ = ξ := by
  have h1 := tendsto_add_two_pi_I_of_tendsto hι hιΔ hs hξ hζ hlim
  have hlt : ∀ n, (ζ n).re < σ := fun n => (hζ n).trans_lt hs
  simp only [fun n => hιγ (ζ n) (hlt n)] at h1
  have hin : Tendsto (fun n => ι (ζ n)) atTop (𝓝[closedBall 0 1] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.2 (hιΔ _ (hlt n)).le⟩
  have h2 := (hγ ξ (mem_closedBall_zero_iff.2 hξ.le)).tendsto.comp hin
  exact tendsto_nhds_unique h2 h1

end Cusp

/-- A disc automorphism fixing every point of an arc of the circle is the identity. -/
theorem eq_id_of_fix_arc {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) {ξ₀ : ℂ} (hξ₀ : ‖ξ₀‖ = 1) {ε : ℝ}
    (hε : 0 < ε) (hfix : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ ∈ ball ξ₀ ε → γ ξ = ξ) :
    ∀ z : ℂ, ‖z‖ < 1 → γ z = z := by
  obtain ⟨lam, a, hlam, ha, hγeq⟩ := hγ
  -- `γ` is analytic on a disc of radius `R > 1`
  set R : ℝ := if a = 0 then 2 else min 2 (‖a‖⁻¹) with hR
  have hR1 : 1 < R := by
    by_cases h0 : a = 0
    · simp [hR, h0]
    · have : 1 < ‖a‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 h0)).2 ha
      simp only [hR, h0, if_false]
      exact lt_min (by norm_num) this
  have hden : ∀ z ∈ ball (0 : ℂ) R, (1 : ℂ) - star a * z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z‖ < R := mem_ball_zero_iff.1 hz
    have h1 : star a * z = 1 := (sub_eq_zero.1 h0).symm
    have h2 : ‖a‖ * ‖z‖ = 1 := by
      rw [← norm_star a, ← norm_mul, h1, norm_one]
    by_cases h0a : a = 0
    · rw [h0a, norm_zero, zero_mul] at h2; exact zero_ne_one h2
    · have hRle : R ≤ ‖a‖⁻¹ := by simp only [hR, h0a, if_false]; exact min_le_right _ _
      have hapos : 0 < ‖a‖ := norm_pos_iff.2 h0a
      have : ‖a‖ * ‖z‖ < 1 := by
        calc ‖a‖ * ‖z‖ < ‖a‖ * ‖a‖⁻¹ := mul_lt_mul_of_pos_left (hz'.trans_le hRle) hapos
          _ = 1 := mul_inv_cancel₀ hapos.ne'
      linarith
  have han : AnalyticOnNhd ℂ (fun z => γ z - z) (ball 0 R) := by
    have hd : DifferentiableOn ℂ (fun z => γ z - z) (ball 0 R) := by
      have : (fun z => γ z - z) = fun z => lam * ((z - a) / (1 - star a * z)) - z := by
        funext z; rw [hγeq z, diskAut]
      rw [this]
      intro z hz
      have hz' := hden z hz
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact hz'))
    exact hd.analyticOnNhd isOpen_ball
  -- it vanishes on the arc, which accumulates at `ξ₀`
  have hfreq : ∃ᶠ z in 𝓝[≠] ξ₀, (fun z => γ z - z) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set θ := min (min δ ε) 1 / 2 with hθ
    have hθpos : 0 < θ := by positivity
    have hθδ : θ < δ := by
      have := min_le_left (min δ ε) 1; have := min_le_left δ ε; rw [hθ]; linarith
    have hθε : θ < ε := by
      have := min_le_left (min δ ε) 1; have := min_le_right δ ε; rw [hθ]; linarith
    have hθπ : θ < π := by
      have := min_le_right (min δ ε) 1; have := Real.pi_gt_three; rw [hθ]; linarith
    set ξ := ξ₀ * Complex.exp (θ * I) with hξ
    have hξn : ‖ξ‖ = 1 := by rw [hξ, norm_mul, hξ₀, norm_exp_ofReal_mul_I, one_mul]
    have hdist : ‖ξ - ξ₀‖ = ‖Complex.exp (θ * I) - 1‖ := by
      rw [hξ, show ξ₀ * Complex.exp (θ * I) - ξ₀ = ξ₀ * (Complex.exp (θ * I) - 1) by ring,
        norm_mul, hξ₀, one_mul]
    have hle : ‖Complex.exp (θ * I) - 1‖ ≤ θ := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      rwa [mul_comm, Real.norm_of_nonneg hθpos.le] at this
    have hne : ξ ≠ ξ₀ := by
      intro h
      have hξ0 : ξ₀ ≠ 0 := by rw [← norm_ne_zero_iff, hξ₀]; norm_num
      have h1 : Complex.exp (θ * I) = 1 := by
        have := h
        rw [hξ] at this
        exact (mul_eq_left₀ hξ0).1 this
      have h2 := congrArg Complex.im h1
      rw [Complex.exp_ofReal_mul_I_im, one_im] at h2
      exact (Real.sin_pos_of_pos_of_lt_pi hθpos hθπ).ne' h2
    refine ⟨ξ, hδU ⟨?_, hne⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hdist]
      exact hle.trans_lt hθδ
    · simp only [sub_eq_zero]
      refine hfix ξ hξn ?_
      rw [mem_ball, dist_eq_norm, hdist]
      exact hle.trans_lt hθε
  have hξ₀R : ξ₀ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by rw [hξ₀]; exact hR1)
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hξ₀R hfreq
  intro z hz
  have := h0 (mem_ball_zero_iff.2 (hz.trans hR1))
  simpa [sub_eq_zero] using this

/-- **No lens in a cusp.** If `γ ≠ id` is a disc automorphism with `ι (ζ + 2πi) = γ (ι ζ)`, then
`ι {Re ζ ≤ s₀}` contains no lens `Δ ∩ ball ξ₀ ε` at a point `ξ₀` of the circle. -/
theorem false_of_lens_subset_cusp {ι : ℂ → ℂ} {σ : ℝ} (hι : DifferentiableOn ℂ ι {ζ | ζ.re < σ})
    (hιΔ : ∀ ζ : ℂ, ζ.re < σ → ‖ι ζ‖ < 1) {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (hγid : ∃ z : ℂ, ‖z‖ < 1 ∧ γ z ≠ z)
    (hιγ : ∀ ζ : ℂ, ζ.re < σ → ι (ζ + 2 * π * I) = γ (ι ζ)) {s₀ : ℝ} (hs : s₀ < σ)
    {ξ₀ : ℂ} (hξ₀ : ‖ξ₀‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hlens : ∀ w : ℂ, ‖w‖ < 1 → w ∈ ball ξ₀ ε → ∃ ζ : ℂ, ζ.re ≤ s₀ ∧ ι ζ = w) : False := by
  have hγc : ContinuousOn γ (closedBall 0 1) := by
    obtain ⟨lam, a, -, ha, hγeq⟩ := hγ
    intro z hz
    have hd := (diskAut_differentiableAt a z ha (mem_closedBall_zero_iff.1 hz)).const_mul lam
    have : γ = fun z => lam * diskAut a z := funext hγeq
    rw [this]
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hγz⟩ := hγid
  refine hγz (eq_id_of_fix_arc hγ hξ₀ hε (fun ξ hξ hξball => ?_) z hz)
  -- approach `ξ` radially from inside the lens
  set w : ℕ → ℂ := fun n => (((1 : ℝ) - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ξ with hw
  have hwn : ∀ n, ‖w n‖ < 1 := fun n => by
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h3 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [hw, norm_mul, norm_real, hξ, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    linarith
  have hwlim : Tendsto w atTop (𝓝 ξ) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) this
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : Tendsto (fun n : ℕ => (((1 : ℝ) - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (continuous_ofReal.tendsto _).comp (h1.const_sub 1)
      rw [sub_zero, ofReal_one] at this
      exact this
    simpa [hw] using h2.mul_const ξ
  have hev : ∀ᶠ n in atTop, w n ∈ ball ξ₀ ε := hwlim.eventually (isOpen_ball.mem_nhds hξball)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsel : ∀ n, ∃ ζ : ℂ, ζ.re ≤ s₀ ∧ ι ζ = w (n + N) := fun n =>
    hlens _ (hwn _) (hN _ (Nat.le_add_left N n))
  choose ζ hζre hζw using hsel
  have hlim : Tendsto (fun n => ι (ζ n)) atTop (𝓝 ξ) := by
    simp only [hζw]
    exact hwlim.comp (tendsto_add_atTop_nat N)
  exact isFixedPt_of_tendsto_cusp hι hιΔ hγc hιγ hs hξ hζre hlim

end Thurston.MS
