module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-! # Choosing a nearby boundary circle that avoids both divisors -/

open Set Metric

namespace Thurston

/-- A small inward move of a physical collar radius avoids a finite set
throughout the move. The reciprocal radius in the cap coordinate can
also be chosen to avoid a finite set. -/
theorem exists_shifted_reciprocal_radius
    {a ρ : ℝ} (ha : 0 < a) (haρ : a < ρ)
    {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite) (hρ : ρ ∉ S) :
    ∃ r, a < r ∧ r < ρ ∧ Disjoint (Icc r ρ) S ∧ a / r ∉ T := by
  have hρ₀ : 0 < ρ := ha.trans haρ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl ρ hρ
  let l := max a (ρ - δ / 2)
  have hl : l < ρ := max_lt haρ (by linarith)
  have hl₀ : 0 < l := ha.trans_le (le_max_left _ _)
  have hInv : a / ρ < a / l := (div_lt_div_iff_of_pos_left ha hρ₀ hl₀).2 hl
  have hFind : ∃ s ∈ Ioo (a / ρ) (a / l), s ∉ T := by
    by_contra! hn
    exact (Set.Ioo_infinite hInv).not_finite (hT.subset hn)
  obtain ⟨s, hs, hsT⟩ := hFind
  have hs₀ : 0 < s := (div_pos ha hρ₀).trans hs.1
  let r := a / s
  have hlr : l < r := by
    apply (lt_div_iff₀ hs₀).2
    simpa only [mul_comm] using (lt_div_iff₀ hl₀).1 hs.2
  have hrρ : r < ρ := by
    apply (div_lt_iff₀ hs₀).2
    simpa only [mul_comm] using (div_lt_iff₀ hρ₀).1 hs.1
  refine ⟨r, (le_max_left _ _).trans_lt hlr, hrρ, Set.disjoint_left.2 ?_, ?_⟩
  · intro x hx hxS
    have hxB : x ∈ ball ρ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx.2)]
      have hxl : ρ - δ / 2 < x := ((le_max_right _ _).trans_lt hlr).trans_le hx.1
      linarith
    exact hball hxB hxS
  · have h : a / r = s := by dsimp [r]; field_simp [ha.ne', hs₀.ne']
    exact h ▸ hsT

end Thurston
