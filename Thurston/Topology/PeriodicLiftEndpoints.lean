module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # The endpoints of a lift equivariant under a dilation -/

open Set Filter Topology Function

namespace Thurston

/-- A continuous nonzero lift equivariant under a dilation by
`k > 1` tends to zero at its backward end and to infinity in norm
at its forward end. Its rescaled image is bounded on one period. -/
theorem tendsto_dilation_equivariant_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 1 < k) {w : ℝ → E} (hw : Continuous w)
    (hne : ∀ s, w s ≠ 0) (hperiod : ∀ s, w (s + 1) = k • w s) :
    Tendsto w atBot (𝓝 0) ∧ Tendsto (fun s => ‖w s‖) atTop atTop := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hlog : 0 < Real.log k := Real.log_pos hk
  let g (s : ℝ) := Real.exp (-(s * Real.log k)) • w s
  have hg : Continuous g :=
    (Real.continuous_exp.comp ((continuous_id.mul_const _).neg)).smul hw
  have hG (s : ℝ) : g s ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (hne s)
  have hp : Function.Periodic g 1 := by
    intro s
    change Real.exp (-((s + 1) * Real.log k)) • w (s + 1) = g s
    rw [hperiod, show -((s + 1) * Real.log k) = -(s * Real.log k) + -Real.log k by ring,
      Real.exp_add, Real.exp_neg (Real.log k), Real.exp_log hk₀, smul_smul, mul_assoc,
      inv_mul_cancel₀ hk₀.ne', mul_one]
  have hmul (s : ℝ) : ‖w s‖ = Real.exp (s * Real.log k) * ‖g s‖ := by
    change ‖w s‖ = _ * ‖Real.exp (-(s * Real.log k)) • w s‖
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hper (s : ℝ) : g s = g (Int.fract s) := by
    have h := (hp.int_mul ⌊s⌋) (Int.fract s)
    rwa [mul_one, Int.fract_add_floor] at h
  have hFrac (s : ℝ) : Int.fract s ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hnonempty : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn hnonempty hg.norm.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMaxOn hnonempty hg.norm.continuousOn
  have hLow (s : ℝ) : ‖g a‖ ≤ ‖g s‖ := by
    rw [hper s]
    exact ha (hFrac s)
  have hHigh (s : ℝ) : ‖g s‖ ≤ ‖g b‖ := by
    rw [hper s]
    exact hb (hFrac s)
  have hExpBot : Tendsto (fun s : ℝ => Real.exp (s * Real.log k)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hlog)
  have hExpTop : Tendsto (fun s : ℝ => Real.exp (s * Real.log k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hlog)
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.2
    have hUp := hExpBot.mul_const ‖g b‖
    rw [zero_mul] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun s => norm_nonneg _) fun s => ?_
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (hHigh s) (Real.exp_pos _).le
  · apply tendsto_atTop_mono (fun s => ?_) (hExpTop.atTop_mul_const (norm_pos_iff.2 (hG a)))
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (hLow s) (Real.exp_pos _).le

end Thurston
