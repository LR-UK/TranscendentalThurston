module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

/-! # The frontier and the chart of an annular cap band -/

open Set Metric Topology

namespace Thurston

/-- A finite annular band with its closed annulus inside a chart
has no frontier except at its two radii. Its closure stays in the
chart, so the flat crossing bound can use that single coordinate. -/
theorem cap_band_geometry_in_chart
    {X : Type*} [TopologicalSpace X] [T2Space X] (e : OpenPartialHomeomorph X ℂ)
    {r R : ℝ} (hK : closedBall (0 : ℂ) R \ ball 0 r ⊆ e.target) :
    let V := e.symm '' (ball (0 : ℂ) R \ closedBall 0 r)
    IsOpen V ∧ closure V ⊆ e.symm '' (closedBall (0 : ℂ) R \ ball 0 r) ∧ closure V ⊆ e.source ∧
      ∀ y ∈ frontier V, ‖e y‖ = r ∨ ‖e y‖ = R := by
  let V := e.symm '' (ball (0 : ℂ) R \ closedBall 0 r)
  let K := closedBall (0 : ℂ) R \ ball 0 r
  have hVK : ball (0 : ℂ) R \ closedBall 0 r ⊆ K := by
    intro x hx
    exact ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩
  have hV : IsOpen V :=
    e.symm.isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_closedBall) (hVK.trans hK)
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) R).diff isOpen_ball
  have hClose : closure V ⊆ e.symm '' K := closure_minimal (image_mono hVK)
    (hKc.image_of_continuousOn (e.symm.continuousOn.mono hK)).isClosed
  have hChart : e.symm '' K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hK hz)
  refine ⟨hV, hClose, hClose.trans hChart, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hClose (frontier_subset_closure hy)
  rw [e.right_inv (hK hz)]
  have hr : r ≤ ‖z‖ := le_of_not_gt fun h => hz.2 (mem_ball_zero_iff.2 h)
  have hR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz.1
  rcases eq_or_lt_of_le hr with hl | hl
  · exact Or.inl hl.symm
  rcases eq_or_lt_of_le hR with hh | hh
  · exact Or.inr hh
  · have hZ : e.symm z ∈ V :=
      mem_image_of_mem _ ⟨mem_ball_zero_iff.2 hh, fun h => hl.not_ge (mem_closedBall_zero_iff.1 h)⟩
    exact (hy.2 (hV.interior_eq.symm ▸ hZ)).elim

end Thurston
