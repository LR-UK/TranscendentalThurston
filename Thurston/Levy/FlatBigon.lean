module

public import LiZhongQC.Ch07.S25_QuadraticDifferentials

@[expose] public section

/-! # Excluding flat bigons on the uniformising disc -/

open Set LiZhongQC

namespace Thurston

/-- A holomorphic quadratic differential on the disc has no
positively oriented embedded flat polygon with only one or two sides. -/
theorem three_le_sides_of_flat_polygon {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ unitDisc) (hne : ∃ z ∈ unitDisc, φ z ≠ 0)
    {n : ℕ} [NeZero n] (P : PhiPolygon φ n) :
    3 ≤ n := by
  let J : Set (Fin n) := {j | ∃ m : ℕ, meromorphicOrderAt φ (P.vert j) = (m : ℤ) ∧
    P.angle j < 2 * Real.pi / ((m : ℝ) + 2)}
  have hangles : 3 ≤ J.ncard := thm25_2_polygon hφ hne P
  exact hangles.trans (by simpa using Set.ncard_le_card J)

end Thurston

