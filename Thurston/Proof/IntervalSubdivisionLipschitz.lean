module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Set Function Metric
open scoped BigOperators NNReal

namespace Thurston

/-- A finite interval subdivision with Lipschitz pieces gives one
Lipschitz bound on any clipped subinterval. -/
theorem lipschitzOnWith_Icc_of_subdivision {Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) {f : ℝ → Y}
    {u v : ℝ} (hu : τ 0 ≤ u) (hv : v ≤ τ (Fin.last n))
    (K : ℝ≥0) (h : ∀ i : Fin n,
      LipschitzOnWith K f (Icc (τ i.castSucc) (τ i.succ) ∩ Icc u v)) :
    LipschitzOnWith K f (Icc u v) := by
  classical
  apply LipschitzOnWith.of_dist_le_mul
  have hLe (a b : ℝ) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) (hab : a ≤ b) :
      dist (f a) (f b) ≤ (K : ℝ) * dist a b := by
    let clip (x : ℝ) := max a (min b x)
    have hClip : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
    have ht₀ : clip (τ 0) = a := by
      apply max_eq_left
      exact (min_le_right _ _).trans (hu.trans ha.1)
    have ht₁ : clip (τ (Fin.last n)) = b := by
      unfold clip
      rw [min_eq_left (hb.2.trans hv), max_eq_right hab]
    let s (i : ℕ) := if hi : i ≤ n then clip (τ ⟨i, Nat.lt_succ_of_le hi⟩) else b
    have hs₀ : s 0 = a := by
      unfold s
      rw [dite_eq_left (Nat.zero_le n)]
      exact ht₀
    have hs₁ : s n = b := by
      unfold s
      rw [dite_eq_left (le_refl n)]
      exact ht₁
    have hStep (j : ℕ) (hj : j < n) :
        dist (f (s j)) (f (s (j + 1))) ≤ (K : ℝ) * (s (j + 1) - s j) := by
      let i : Fin n := ⟨j, hj⟩
      let x := τ i.castSucc
      let y := τ i.succ
      have hxy : x ≤ y := hτ (Fin.castSucc_le_succ i)
      have hx : s j = clip x := by simp only [s, hj.le, dite_true, x]; rfl
      have hy : s (j + 1) = clip y := by simp only [s, Nat.succ_le_of_lt hj, dite_true, y]; rfl
      rw [hx, hy]
      by_cases he : clip x = clip y
      · rw [he, dist_self, sub_self, mul_zero]
      have hxb : x ≤ b := by
        by_contra! hxb
        apply he
        change max a (min b x) = max a (min b y)
        rw [min_eq_left hxb.le, min_eq_left (hxb.le.trans hxy)]
      have hay : a ≤ y := by
        by_contra! hay
        apply he
        change max a (min b x) = max a (min b y)
        rw [max_eq_left ((min_le_right _ _).trans (hxy.trans hay.le)),
          max_eq_left ((min_le_right _ _).trans hay.le)]
      have haClip (t : ℝ) : a ≤ clip t := le_max_left _ _
      have hClipb (t : ℝ) : clip t ≤ b := max_le hab (min_le_left _ _)
      have hxLow : x ≤ clip x := le_max_of_le_right (le_min hxb le_rfl)
      have hyHi : clip y ≤ y := max_le hay (min_le_right _ _)
      have hm₁ : clip x ∈ Icc x y ∩ Icc u v :=
        ⟨⟨hxLow, (hClip hxy).trans hyHi⟩, ha.1.trans (haClip x) , (hClipb x).trans hb.2⟩
      have hm₂ : clip y ∈ Icc x y ∩ Icc u v :=
        ⟨⟨hxLow.trans (hClip hxy), hyHi⟩, ha.1.trans (haClip y), (hClipb y).trans hb.2⟩
      have hd := (h i).dist_le_mul _ hm₁ _ hm₂
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hClip hxy)), neg_sub] at hd
    calc
      dist (f a) (f b) ≤ ∑ j ∈ Finset.range n, dist (f (s j)) (f (s (j + 1))) := by
        simpa only [Function.comp_apply, hs₀, hs₁, Nat.succ_eq_add_one] using
          (dist_le_range_sum_dist (f ∘ s) n)
      _ ≤ ∑ j ∈ Finset.range n, (K : ℝ) * (s (j + 1) - s j) :=
        Finset.sum_le_sum fun j hj => hStep j (Finset.mem_range.1 hj)
      _ = (K : ℝ) * dist a b := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, hs₀, hs₁,
          Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact hLe a b ha hb hab
  · simpa only [dist_comm] using hLe b a hb ha hba

end Thurston


