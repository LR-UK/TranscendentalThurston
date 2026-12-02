module

public import Thurston.Topology.AnnulusSides
public import Thurston.Topology.RingRegion
public import TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section

/-! # A ring region between curves in a round annulus stays in the annulus (band route A, M2)

**Theorem** (`ringRegion_subset_annulus`). Let `O`, `I` be Jordan curves in the round annulus
`a < |w| < b` (`0 ≤ a`), with `0` in the filled hull of `I`. Then `ringRegion O I` lies in the
annulus.

**Proof.** `filledHull O` lies in the closed convex hull of `O`, hence in a closed disc of radius
`max_O |w| < b`. The closed disc `|w| ≤ a` is connected, misses `I` and contains `0`, so it lies in
`filledHull I`, which `ringRegion O I` avoids.
-/

open Set Metric TauCeti

noncomputable section

namespace Thurston

/-- **A ring region between curves in a round annulus lies in the annulus.** -/
theorem ringRegion_subset_annulus {O I : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hO : IsJordanCurve O)
    (hI : IsJordanCurve I) (hOm : O ⊆ LiZhongQC.annulus a b) (hIm : I ⊆ LiZhongQC.annulus a b)
    (h0 : (0 : ℂ) ∈ filledHull I) : ringRegion O I ⊆ LiZhongQC.annulus a b := by
  intro w hw
  -- outer bound
  obtain ⟨p, hp, hpmax⟩ := hO.isCompact.exists_isMaxOn hO.nonempty continuous_norm.continuousOn
  have hOball : O ⊆ closedBall 0 ‖p‖ := fun y hy => by
    rw [mem_closedBall_zero_iff]; exact hpmax hy
  have hfh : filledHull O ⊆ closedBall 0 ‖p‖ :=
    (filledHull_subset_closedConvexHull hO.nonempty).trans
      (closedConvexHull_min hOball (convex_closedBall 0 _) isClosed_closedBall)
  have hwO : ‖w‖ ≤ ‖p‖ := mem_closedBall_zero_iff.1 (hfh hw.1.1)
  -- inner bound
  have hdisj : Disjoint (closedBall (0 : ℂ) a) I := disjoint_left.2 fun y hy hyI => by
    have := (hIm hyI).1
    rw [mem_closedBall_zero_iff] at hy
    linarith
  have hin : closedBall (0 : ℂ) a ⊆ filledHull I := by
    rcases inside_or_outside hI (convex_closedBall (0 : ℂ) a).isPreconnected hdisj with h | h
    · exact h.trans diff_subset
    · exact absurd h0 (h (mem_closedBall_self ha))
  have hwa : a < ‖w‖ := by
    by_contra hle
    exact hw.2 (hin (mem_closedBall_zero_iff.2 (not_lt.1 hle)))
  exact ⟨hwa, hwO.trans_lt (hOm hp).2⟩

end Thurston
