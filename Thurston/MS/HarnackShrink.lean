module

public import TauCeti.Analysis.PDE.Harnack.Planar
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Thurston.MS.ExtendById

@[expose] public section

/-! # Shrinking near an omitted point (step MS-2, analytic core)

Let `f` be holomorphic on the unit disc, bounded by `B` and without zeros. Then on the disc of
radius `r < 1`,
`‖f z‖ ≤ B (‖f 0‖ / B) ^ ((1 - r) / (1 + r))`.
In particular `f` is uniformly small on `closedBall 0 r` once `f 0` is small.

**Use.** Boundary shrinking (MS-2) for an open set `U` inside the unit disc. Let `π` be a
holomorphic covering of `U` by the disc, `w` a frontier point of `U`, and `f = π - w`. Then
`‖f‖ ≤ 2` and `f` has no zeros. A point at hyperbolic distance `≤ C` from `0` lies in
`closedBall 0 r` with `r = tanh (C / 2)`. So the images of these points tend to `w`, uniformly,
as `π 0 → w`. Neither Schottky's theorem nor the modular function is needed, because `U` is
bounded.

**Proof.** `u = log B - log ‖f‖` is harmonic (Mathlib `AnalyticAt.harmonicAt_log_norm`) and
nonnegative. Harnack's inequality at the centre (Tau Ceti) gives `u z ≥ (1 - r)/(1 + r) · u 0`.
-/

open Set Metric InnerProductSpace unitInterval Filter Topology

namespace Thurston.MS

theorem log_norm_le_of_harnack {f : ℂ → ℂ} {B r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ B) (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Real.log ‖f z‖ ≤
      Real.log B - (1 - r) / (1 + r) * (Real.log B - Real.log ‖f 0‖) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hr)
  set u : ℂ → ℝ := fun w => Real.log B - Real.log ‖f w‖ with hu
  have hharm : HarmonicOnNhd u (ball 0 1) := by
    intro w hw
    have ha : AnalyticAt ℂ f w :=
      hf.analyticAt (isOpen_ball.mem_nhds hw)
    exact (harmonicAt_const (Real.log B)).sub (ha.harmonicAt_log_norm (hne w hw))
  have hnonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ u w := by
    intro w hw
    have hpos : 0 < ‖f w‖ := norm_pos_iff.2 (hne w hw)
    simp only [hu, sub_nonneg]
    exact Real.log_le_log hpos (hB w hw)
  have hH := (hharm.harnack_inequality_center hnonneg (w := z) (by simpa using hzb)).1
  simp only [sub_zero] at hH
  have hu0 : 0 ≤ u 0 := hnonneg 0 h0
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hmono : (1 - r) / (1 + r) ≤ (1 - ‖z‖) / (1 + ‖z‖) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hc : (1 - r) / (1 + r) * u 0 ≤ u z :=
    (mul_le_mul_of_nonneg_right hmono hu0).trans hH
  simp only [hu] at hc
  linarith

/-- **Shrinking near an omitted point.** -/
theorem norm_le_of_harnack {f : ℂ → ℂ} {B r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ B) (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (‖f 0‖ / B) ^ ((1 - r) / (1 + r)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hr)
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.2 (hne 0 h0)
  have hfz : 0 < ‖f z‖ := norm_pos_iff.2 (hne z hzb)
  have hBpos : 0 < B := hf0.trans_le (hB 0 h0)
  have hL := log_norm_le_of_harnack hf hne hB hr hz
  set c := (1 - r) / (1 + r) with hcdef
  have hq : 0 < ‖f 0‖ / B := div_pos hf0 hBpos
  have hrhs : 0 < B * (‖f 0‖ / B) ^ c := mul_pos hBpos (Real.rpow_pos_of_pos hq c)
  rw [← Real.log_le_log_iff hfz hrhs, Real.log_mul hBpos.ne' (Real.rpow_pos_of_pos hq c).ne',
    Real.log_rpow hq, Real.log_div hf0.ne' hBpos.ne']
  linarith

/-- Every value `k (t, x)` lies in the image of `closedBall 0 r` under a holomorphic map of the
unit disc into `U` that sends `0` to `x`. For a holomorphic covering `Δ → U`, this is hyperbolic
displacement at most `2 artanh r`. -/
def IsDiscBounded (U : Set ℂ) (k : I × U → U) (r : ℝ) : Prop :=
  ∀ x : U, ∃ π : ℂ → ℂ, DifferentiableOn ℂ π (ball 0 1) ∧ MapsTo π (ball 0 1) U ∧ π 0 = x ∧
    ∀ t : I, ∃ z : ℂ, ‖z‖ ≤ r ∧ π z = k (t, x)

/-- The quantitative estimate: `‖k (t, x) - w‖ ≤ 2 (‖x - w‖ / 2) ^ ((1 - r) / (1 + r))` for every
point `w ∉ U` with `‖w‖ ≤ 1`. -/
theorem norm_sub_le_of_isDiscBounded {U : Set ℂ} (hU : U ⊆ ball 0 1) {k : I × U → U} {r : ℝ}
    (hr : r < 1) (hk : IsDiscBounded U k r) {w : ℂ} (hwU : w ∉ U) (hw : ‖w‖ ≤ 1) (x : U)
    (t : I) :
    ‖(k (t, x) : ℂ) - w‖ ≤ 2 * (‖(x : ℂ) - w‖ / 2) ^ ((1 - r) / (1 + r)) := by
  obtain ⟨π, hπ, hπU, hπ0, hπk⟩ := hk x
  obtain ⟨z, hz, hzk⟩ := hπk t
  have hf : DifferentiableOn ℂ (fun u => π u - w) (ball 0 1) := hπ.sub_const w
  have hne : ∀ u ∈ ball (0 : ℂ) 1, π u - w ≠ 0 := fun u hu h =>
    hwU (sub_eq_zero.1 h ▸ hπU hu)
  have hB : ∀ u ∈ ball (0 : ℂ) 1, ‖π u - w‖ ≤ 2 := by
    intro u hu
    have h1 : ‖π u‖ < 1 := mem_ball_zero_iff.1 (hU (hπU hu))
    calc ‖π u - w‖ ≤ ‖π u‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have := norm_le_of_harnack hf hne hB hr hz
  simpa only [hzk, hπ0] using this

/-- **Boundary shrinking (MS-2).** An isotopy of an open set `U` of the unit disc that moves each
point within a disc-bounded holomorphic image shrinks at the frontier of `U`. -/
theorem shrinksAtFrontier_of_isDiscBounded {U : Set ℂ} (hU : U ⊆ ball 0 1) {k : I × U → U}
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hk : IsDiscBounded U k r) (hUo : IsOpen U) :
    ShrinksAtFrontier U k := by
  intro w hw N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hwU : w ∉ U := fun h => (hUo.frontier_eq ▸ hw).2 h
  have hwn : ‖w‖ ≤ 1 := by
    have : w ∈ closure U := frontier_subset_closure hw
    exact mem_closedBall_zero_iff.1
      ((closure_mono hU).trans closure_ball_subset_closedBall this)
  set c := (1 - r) / (1 + r) with hc
  have hcpos : 0 < c := div_pos (by linarith) (by linarith)
  set δ := 2 * (ε / 4) ^ c⁻¹ with hδ
  have hε4 : 0 ≤ ε / 4 := by positivity
  have hδpos : 0 < δ := by
    have : 0 < (ε / 4) ^ c⁻¹ := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hδc : (δ / 2) ^ c = ε / 4 := by
    rw [hδ, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact Real.rpow_inv_rpow hε4 hcpos.ne'
  refine ⟨ball w δ, ball_mem_nhds w hδpos, fun t x hx => hεN ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hxw : ‖(x : ℂ) - w‖ < δ := by rwa [mem_ball, dist_eq_norm] at hx
  calc ‖(k (t, x) : ℂ) - w‖ ≤ 2 * (‖(x : ℂ) - w‖ / 2) ^ c :=
        norm_sub_le_of_isDiscBounded hU hr hk hwU hwn x t
    _ ≤ 2 * (δ / 2) ^ c := by
        gcongr
    _ = ε / 2 := by rw [hδc]; ring
    _ < ε := by linarith

end Thurston.MS
