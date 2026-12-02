module

public import Thurston.Levy.AnalyticRoundCoordinate
public import Thurston.Levy.FiniteHolomorphicCoordinateDiscs

@[expose] public section

/-! # Disjoint analytic round discs about a finite divisor -/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Each point of a finite family in an open set can be removed by a
round coordinate disc whose whole chart lies in the open set. Its
closed disc contains no other center. -/
theorem exists_disjoint_round_excision_coordinates
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (p : I → X) (hp : Injective p)
    {U : Set X} (hU : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ (r : I → ℝ) (H : I → PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω),
      (∀ i, 0 < r i ∧ H i 0 = p i ∧ (H i).target ⊆ U ∧
        closedBall 0 (r i) ⊆ (H i).source) ∧
      (Pairwise fun i j => Disjoint (H i '' closedBall 0 (r i)) (H j '' closedBall 0 (r j))) ∧
      ∀ i j, p j ∈ (H i).target → j = i := by
  classical
  obtain ⟨R, f, hR, hSep⟩ := exists_disjoint_holomorphic_coordinate_discs p hp hU hpU
  have h (i : I) : ∃ H : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω,
      H.source = ball 0 (R i) ∧ H.target = f i '' ball 0 (R i) ∧ EqOn H (f i) (ball 0 (R i)) :=
    exists_analytic_partialDiffeomorph_of_round_coordinate (hR i).1
      (fun _ hz => (hR i).2.2.2.2.1 _ (ball_subset_closedBall hz)) (hR i).2.2.2.2.2
  choose H hS hT hEq using h
  let r (i : I) := R i / 2
  have hr (i : I) : 0 < r i := half_pos (hR i).1
  have hSB (i : I) : closedBall (0 : ℂ) (r i) ⊆ ball 0 (R i) :=
    closedBall_subset_ball (half_lt_self (hR i).1)
  have h₀ (i : I) : H i 0 = p i := (hEq i (mem_ball_self (hR i).1)).trans (hR i).2.1
  have hH (i : I) : H i '' closedBall 0 (r i) ⊆ f i '' closedBall 0 (R i) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ball_subset_closedBall (hSB i hz), (hEq i (hSB i hz)).symm⟩
  have hDis : Pairwise fun i j => Disjoint (H i '' closedBall 0 (r i)) (H j '' closedBall 0 (r j)) :=
    fun i j hij => (hSep hij).mono (hH i) (hH j)
  refine ⟨r, H, fun i => ⟨hr i, h₀ i, ?_, (hS i).symm ▸ hSB i⟩, hDis, ?_⟩
  · rw [hT i]
    rintro _ ⟨z, hz, rfl⟩
    exact (hR i).2.2.1 (ball_subset_closedBall hz)
  · intro i j hj
    by_contra! he
    rw [hT i] at hj
    exact Set.disjoint_left.1 (hSep he) ⟨0, mem_closedBall_self (hR j).1.le, (hR j).2.1⟩
      (image_mono ball_subset_closedBall hj)

end Thurston
