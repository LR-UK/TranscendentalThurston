module

public import Thurston.MS.CoreDisplacement
public import Thurston.MS.CuspLift

@[expose] public section

/-! # The lift of a change of marking fixes the circle

Let `X` be a compact Riemann surface, `A ⊂ X` finite, and `π` a holomorphic covering of
`X ∖ A` by the unit disc (`IsHoloDiscCover A π`). Let `F` be continuous on the closed disc, map
the open disc into itself, and commute with every disc automorphism `γ` with `π ∘ γ = π` on the
disc (the deck transformations, `IsHoloDiscCover.exists_deck`). Then `F` fixes every point of the
unit circle (`lift_eq_self_on_circle`).

In the application `F` is the lift of a self-map `h` of `X` fixing `A` pointwise. The covering
relation `π ∘ F = h ∘ π` itself is not needed for this conclusion.

**Proof.** There is a compact `K ⊆ X ∖ A` with every point `ξ` of the circle a limit of points
`w_n ∈ π⁻¹ K` (`exists_compact_core`). On `π⁻¹ K` the hyperbolic displacement of `F` is bounded
(`exists_hyperbolicDist_le_of_isCompact`), so `F ξ = ξ` (`eq_of_tendsto_of_hyperbolicDist_le`).
-/

open Set Metric Filter Topology Complex
open scoped Manifold

namespace Thurston.MS

/-- **The lift of a change of marking fixes the circle.** -/
theorem lift_eq_self_on_circle {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {A : Set X} (hA : A.Finite) {π : ℂ → X}
    (hπ : IsHoloDiscCover A π) {F : ℂ → ℂ} (hFc : ContinuousOn F (closedBall 0 1))
    (hFΔ : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1)
    (hFdeck : ∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
      ∀ w : ℂ, ‖w‖ < 1 → F (γ w) = γ (F w))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) : F ξ = ξ := by
  obtain ⟨K, hK, hKA, hlim⟩ := exists_compact_core hA hπ
  obtain ⟨C, hC⟩ := exists_hyperbolicDist_le_of_isCompact hπ
    (hFc.mono ball_subset_closedBall) hFΔ hFdeck hK hKA
  have hsel : ∀ n : ℕ, ∃ w : ℂ, ‖w‖ < 1 ∧ w ∈ ball ξ (1 / ((n : ℝ) + 1)) ∧ π w ∈ K :=
    fun n => hlim ξ hξ _ (by positivity)
  choose w hw hwξ hwK using hsel
  have hwlim : Tendsto w atTop (𝓝 ξ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (mem_ball.1 (hwξ n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact eq_of_tendsto_of_hyperbolicDist_le hFc hξ hw (fun n => hFΔ _ (hw n)) hwlim
    (fun n => hC _ (hw n) (hwK n))

end Thurston.MS
