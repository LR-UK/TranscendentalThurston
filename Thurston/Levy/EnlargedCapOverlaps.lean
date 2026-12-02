module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-! # The annular overlaps obtained by enlarging outward cap discs -/

open Set Metric
namespace Thurston

/-- An enlarged cap avoiding the other closed caps overlaps the core
in exactly its outer annular band. The core and the closed caps must
cover the surface. -/
theorem enlarged_cap_inter_core_eq_image_annular_band
    {I X : Type*} (K : Set X) (Φ : I → ℂ → X) (i : I) {r : ℝ} (hr : 1 < r)
    (hinj : InjOn (Φ i) (closedBall 0 r))
    (hcover : K ∪ (⋃ j : I, Φ j '' closedBall (0 : ℂ) 1) = univ)
    (hinside : Disjoint K (Φ i '' closedBall (0 : ℂ) 1))
    (havoid : ∀ j, j ≠ i → Disjoint (Φ i '' ball (0 : ℂ) r) (Φ j '' closedBall (0 : ℂ) 1)) :
    (Φ i '' ball (0 : ℂ) r) ∩ K =
      Φ i '' (ball (0 : ℂ) r \ closedBall 0 1) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    exact ⟨z, ⟨hz, fun hn => Set.disjoint_left.1 hinside hx (mem_image_of_mem _ hn)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hz₁⟩, rfl⟩
    have hl := mem_image_of_mem (Φ i) hz
    refine ⟨hl, ?_⟩
    have hx : Φ i z ∈ K ∪ (⋃ j : I, Φ j '' closedBall (0 : ℂ) 1) := hcover.symm ▸ mem_univ _
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i
      · subst j
        obtain ⟨w, hw, he⟩ := hj
        have hzEq : w = z := hinj (closedBall_subset_closedBall hr.le hw) (ball_subset_closedBall hz) he
        exact (hz₁ (hzEq ▸ hw)).elim
      · exact (Set.disjoint_left.1 (havoid j hji) hl hj).elim

/-- Adding enlarged caps covers the punctured surface if the original
core and closed caps cover it, with each puncture removed. -/
theorem union_core_and_enlarged_caps_sdiff_eq_compl
    {I X : Type*} (K P : Set X) (Φ : I → ℂ → X) (r : I → ℝ)
    (hr : ∀ i, 1 < r i) (hK : K ⊆ Pᶜ)
    (hcover : K ∪ (⋃ i, Φ i '' closedBall (0 : ℂ) 1) = univ) :
    K ∪ (⋃ i, Φ i '' ball (0 : ℂ) (r i) \ P) = Pᶜ := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with hx | hx
    · exact hK hx
    · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      exact hx.2
  · intro x hx
    have hx' : x ∈ K ∪ (⋃ i, Φ i '' closedBall (0 : ℂ) 1) := hcover.symm ▸ mem_univ _
    rcases hx' with hx' | hx'
    · exact Or.inl hx'
    · obtain ⟨i, hx'⟩ := mem_iUnion.1 hx'
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono (closedBall_subset_ball (hr i)) hx', hx⟩)

/-- Every intersection of two enlarged caps is already in the open core.
Thus adding other enlarged caps leaves the overlap of a new cap unchanged. -/
theorem enlarged_caps_inter_subset_core
    {I X : Type*} {K : Set X} {C U : I → Set X}
    (hcover : K ∪ (⋃ i, C i) = univ)
    (havoid : ∀ i j, j ≠ i → Disjoint (U i) (C j))
    {i j : I} (hij : i ≠ j) : U i ∩ U j ⊆ K := by
  rintro x ⟨hi, hj⟩
  have hx : x ∈ K ∪ (⋃ i, C i) := hcover.symm ▸ mem_univ x
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    by_cases hki : k = i
    · subst k
      exact (Set.disjoint_left.1 (havoid j i hij) hj hk).elim
    · exact (Set.disjoint_left.1 (havoid i k hki) hi hk).elim

end Thurston
