module

public import Thurston.Modulus.CurveModulus
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! # Buffered round coordinates on a plumbing neck -/

open Set Metric Filter Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- A uniform relative buffer fits around the two boundary circles of
a rescaled neck. The usable radii are 1 and `R`, while the chart
extends to radii `1 / 2` and `2 * R`. -/
theorem closedBall_subset_buffered_annulus {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : ‖z‖ = 1 ∨ ‖z‖ = R) :
    closedBall z ((1 / 4 : ℝ) * ‖z‖) ⊆ annulus (1 / 2) (2 * R) := by
  have hz₁ : 1 ≤ ‖z‖ := hz.elim (fun h => h.symm.le) (fun h => h ▸ hR)
  have hzR : ‖z‖ ≤ R := hz.elim (fun h => h.symm ▸ hR) (fun h => h.le)
  intro w hw
  have hDist : ‖w - z‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
    rw [← dist_eq_norm]
    exact hw
  have hUp := norm_sub_norm_le w z
  have hDown := norm_sub_norm_le z w
  rw [norm_sub_rev] at hDown
  show (1 / 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 2 * R
  constructor <;> linarith

/-- Normalize a sufficiently long round annular chart to the two
marked neck circles and retain a uniform chart buffer. -/
theorem ConfAnnulus.exists_buffered_neck
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (D : ConfAnnulus X)
    (hGap : 4 * D.r₁ < D.r₂) :
    ∃ E : ConfAnnulus X,
      let R := D.r₂ / (4 * D.r₁)
      E.r₁ = 1 / 2 ∧ E.r₂ = 2 * R ∧
      (∀ z : ℂ, E.e z = D.e ((((2 * D.r₁ : ℝ) : ℂ)) * z)) ∧
      closedBall (0 : ℂ) R \ ball 0 1 ⊆ E.dom ∧
      ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = R →
        closedBall z ((1 / 4 : ℝ) * ‖z‖) ⊆ E.dom := by
  let R := D.r₂ / (4 * D.r₁)
  let a := 2 * D.r₁
  have ha : 0 < a := mul_pos (by norm_num) D.pos
  have hR : 1 < R := (one_lt_div (mul_pos (by norm_num) D.pos)).2 hGap
  have hLo : a * (1 / 2) = D.r₁ := by dsimp [a]; ring
  have hHi : a * (2 * R) = D.r₂ := by
    dsimp [a, R]
    field_simp [D.pos.ne']
    ring
  let g (z : ℂ) : ℂ := (a : ℂ) * z
  have hG : Differentiable ℂ g := by
    unfold g
    fun_prop
  have hMap {z : ℂ} (hz : z ∈ annulus (1 / 2) (2 * R)) : g z ∈ D.dom := by
    change D.r₁ < ‖g z‖ ∧ ‖g z‖ < D.r₂
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, ← hLo, ← hHi]
    exact ⟨mul_lt_mul_of_pos_left hz.1 ha, mul_lt_mul_of_pos_left hz.2 ha⟩
  let E : ConfAnnulus X :=
    { r₁ := 1 / 2
      r₂ := 2 * R
      pos := by norm_num
      lt := by linarith
      e := D.e ∘ g
      inj := by
        intro x hx y hy h
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (D.inj (hMap hx) (hMap hy) h)
      holo := fun z hz =>
        (D.holo (g z) (hMap hz)).comp z
          (mdifferentiableAt_iff_differentiableAt.2 hG.differentiableAt) }
  refine ⟨E, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · intro z hz
    have hz₁ : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz.2 (mem_ball_zero_iff.2 h))
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz.1
    change (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2 * R
    constructor <;> linarith
  · exact fun z hz => closedBall_subset_buffered_annulus hR.le hz

/-- Pinching a plumbing parameter to zero gives necks of arbitrarily large
logarithmic length, even after discarding a fixed annulus at each end. -/
theorem tendsto_buffered_plumbing_length {c : ℝ} (hc : 0 < c)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hLim : Filter.Tendsto r Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => Real.log (c ^ 2 / (4 * r n))) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro L
  have hε : 0 < c ^ 2 / (4 * Real.exp L) := div_pos (by positivity) (by positivity)
  have hN : ∀ᶠ n in Filter.atTop, r n < c ^ 2 / (4 * Real.exp L) :=
    hLim.eventually (Iio_mem_nhds hε)
  filter_upwards [hN] with n hn
  have hM := (lt_div_iff₀ (show 0 < 4 * Real.exp L by positivity)).1 hn
  have hExp : Real.exp L < c ^ 2 / (4 * r n) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (hr n))).2
    calc
      Real.exp L * (4 * r n) = r n * (4 * Real.exp L) := by ring
      _ < c ^ 2 := hM
  have h := Real.log_lt_log (Real.exp_pos L) hExp
  simpa only [Real.log_exp] using h.le

end Thurston

