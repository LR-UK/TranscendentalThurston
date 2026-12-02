module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter Topology
open scoped ENNReal

namespace Thurston

/-- A bound valid on every compact interior band extends to the
whole width, including for an extended intersection count. -/
theorem full_width_mul_le_of_interior_bands {w : ℝ} (hw : 0 < w) {N L : ℝ≥0∞}
    (h : ∀ u v : ℝ, 0 < u → v < w → ENNReal.ofReal (v - u) * N ≤ L) :
    ENNReal.ofReal w * N ≤ L := by
  let r (n : ℕ) := (w / 2) / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (w / 2)).comp (tendsto_add_atTop_nat 1)
  have hW : Tendsto (fun n => ENNReal.ofReal (w - r n - r n)) atTop (𝓝 (ENNReal.ofReal w)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [sub_zero] using (tendsto_const_nhds.sub hr).sub hr)
  have hT := ENNReal.Tendsto.mul_const hW (b := N) (Or.inl (ENNReal.ofReal_pos.2 hw).ne')
  apply le_of_tendsto hT
  exact Eventually.of_forall fun n =>
    h (r n) (w - r n) (by dsimp [r]; positivity)
      (sub_lt_self _ (by dsimp [r]; positivity))

end Thurston
