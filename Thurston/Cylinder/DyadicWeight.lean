module

public import Thurston.Cylinder.BackgroundMetric

@[expose] public section

/-! # The chosen pointwise weight of the dyadic density (Q0002 step L3)

Codex (Q0002): for each lower semicontinuous auxiliary density, carry a weight relative to `ds₀`
that is chosen at every point of `Y`, not as an a.e. class. For the dyadic density
`⨆_j 2^{-j} 1_{W_j} |q|^{1/2}` with open `W_j`, the weight is
`w = ⨆_j 1_{W_j} 2^{-j} |q|^{1/2}/σ` (`dyadicWeight`).

* `lowerSemicontinuous_dyadicWeight`: `w` is lower semicontinuous on `Y`.
* `dyadicWeight_mul_le`: `w · σ ≤ ρ_aux` at every point of every chart (domination, for L4).
* `le_dyadicWeight`: `w ≥ 2^{-j} |q|^{1/2}/σ` on `W_j` (the hypothesis of `bg_traj_cost`, for L5).
-/

open Set Filter Topology LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The chosen weight `⨆_j 1_{W_j} 2^{-j} |q|^{1/2}/σ` of the dyadic density. -/
def dyadicWeight (ψ : PartitionOfUnity Y Y) (q : Y → ℂ → ℂ) (W : ℕ → Set Y) (p : Y) : ℝ≥0∞ :=
  ⨆ j : ℕ, (W j).indicator (fun p => ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ q p)) p

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- The indicator of an open set times a continuous function is lower semicontinuous. -/
theorem lowerSemicontinuous_indicator_of_continuousOn {W : Set Y} (hW : IsOpen W)
    {f : Y → ℝ≥0∞} (hf : ∀ p ∈ W, ContinuousAt f p) : LowerSemicontinuous (W.indicator f) := by
  intro p y hy
  by_cases hp : p ∈ W
  · rw [indicator_of_mem hp] at hy
    filter_upwards [hf p hp (lt_mem_nhds hy), hW.mem_nhds hp] with p' hp' hW'
    rwa [indicator_of_mem hW']
  · rw [indicator_of_notMem hp] at hy
    exact absurd hy (ENNReal.not_lt_zero)

variable {ψ : PartitionOfUnity Y Y}

/-- **The chosen dyadic weight is lower semicontinuous.** -/
theorem lowerSemicontinuous_dyadicWeight (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {W : ℕ → Set Y} (hW : ∀ j, IsOpen (W j)) :
    LowerSemicontinuous (dyadicWeight ψ q W) :=
  lowerSemicontinuous_iSup fun j => lowerSemicontinuous_indicator_of_continuousOn (hW j)
    fun p _ => ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (continuousAt_qRatio hψ hq p))

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **The chosen weight dominates `2^{-j}|q|^{1/2}/σ` on `W_j`.** -/
theorem le_dyadicWeight (q : Y → ℂ → ℂ) (W : ℕ → Set Y) {j : ℕ} {p : Y} (hp : p ∈ W j) :
    ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ q p) ≤ dyadicWeight ψ q W p := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun j : ℕ => (W j).indicator
    (fun p => ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ q p)) p) j)
  rw [indicator_of_mem hp]

/-- **Domination**: at every point of every chart, `w · σ ≤ ρ_aux`. -/
theorem dyadicWeight_mul_le (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (W : ℕ → Set Y) {x : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    dyadicWeight ψ q W ((chartAt ℂ x).symm z) * ENNReal.ofReal (bgCoeff ψ x z) ≤
      dyadicDensity q W x z := by
  have hzs : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hσ : 0 < bgCoeff ψ x z := bgCoeff_pos hψ x hz
  have hratio : qRatio ψ q ((chartAt ℂ x).symm z) * bgCoeff ψ x z = Real.sqrt ‖q x z‖ := by
    rw [qRatio_chart hψ hq hzs, (chartAt ℂ x).right_inv hz]
    field_simp
  rw [dyadicWeight, ENNReal.iSup_mul]
  refine iSup_le fun j => ?_
  by_cases hW : (chartAt ℂ x).symm z ∈ W j
  · rw [indicator_of_mem hW]
    refine le_trans (le_of_eq ?_) (le_dyadicDensity q W hz hW)
    have h2 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hq0 : 0 ≤ qRatio ψ q ((chartAt ℂ x).symm z) := by
      rw [qRatio_chart hψ hq hzs]
      exact div_nonneg (Real.sqrt_nonneg _) (bgCoeff_pos hψ x ((chartAt ℂ x).map_source hzs)).le
    rw [← ENNReal.ofReal_mul (mul_nonneg h2.le hq0), mul_assoc, hratio, ENNReal.ofReal_mul h2.le,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  · rw [indicator_of_notMem hW, zero_mul]
    exact bot_le

end Thurston
