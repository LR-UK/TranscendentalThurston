module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Compact annuli inside open neighbourhoods of a round cap circle -/

open Set Metric Topology
noncomputable section
namespace Thurston

/-- An open set containing a positive-radius circle contains an
entire closed annulus with that circle strictly between its bounds. -/
theorem exists_closed_annulus_inside_circle_neighbourhood
    {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hSphere : sphere (0 : ℂ) r ⊆ U) :
    ∃ a b : ℝ, 0 < a ∧ a < r ∧ r < b ∧ closedBall (0 : ℂ) b \ ball 0 a ⊆ U := by
  obtain ⟨ε, hε, hThick⟩ := (isCompact_sphere (0 : ℂ) r).exists_cthickening_subset_open hU hSphere
  let δ := min ε r / 2
  have hδ : 0 < δ := half_pos (lt_min hε hr)
  have hδr : δ < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  have hδε : δ ≤ ε := (half_le_self (lt_min hε hr).le).trans (min_le_left _ _)
  refine ⟨r - δ, r + δ, sub_pos.2 hδr, sub_lt_self _ hδ, lt_add_of_pos_right _ hδ, ?_⟩
  intro z hz
  have hzl : r - δ ≤ ‖z‖ := le_of_not_gt fun h => hz.2 (mem_ball_zero_iff.2 h)
  have hzu : ‖z‖ ≤ r + δ := mem_closedBall_zero_iff.1 hz.1
  have hn : 0 < ‖z‖ := (sub_pos.2 hδr).trans_le hzl
  let w := (r / ‖z‖) • z
  have hw : w ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm]
    change ‖(r / ‖z‖) • z‖ = r
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
  apply hThick
  refine mem_cthickening_of_dist_le _ _ _ _ hw ?_
  rw [dist_eq_norm, show z - w = (1 - r / ‖z‖) • z by simp [w, sub_smul], norm_smul, Real.norm_eq_abs]
  have hAbs : |(1 - r / ‖z‖) * ‖z‖| = |1 - r / ‖z‖| * ‖z‖ := by
    rw [abs_mul, abs_of_nonneg hn.le]
  have hmul : (1 - r / ‖z‖) * ‖z‖ = ‖z‖ - r := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  rw [← hAbs, hmul]
  exact (abs_le.2 ⟨by linarith, by linarith⟩ : |‖z‖ - r| ≤ δ).trans hδε

end Thurston
