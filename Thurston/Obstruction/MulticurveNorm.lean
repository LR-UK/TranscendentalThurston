module

public import Thurston.Foliation.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # The norm estimate for a finitely supported weighted multicurve -/

open Set LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- If each weighted curve has squared norm at most `B`, the sum over `s`
has squared norm at most `s.card² * B`. This works for extended moduli as well. -/
theorem normSq_sum_weightedCurve_le {ι : Type*} (s : Finset ι)
    (m : MarkedStructure S) (γ : ι → SimpleClass A) (w : ι → ℝ≥0) {B : ℝ≥0∞}
    (hB : ∀ i ∈ s, (w i : ℝ≥0∞) ^ 2 * normSq m (weightedCurve A 1 (γ i)) ≤ B) :
    normSq m (fun β => ∑ i ∈ s, weightedCurve A (w i) (γ i) β) ≤
      (s.card : ℝ≥0∞) ^ 2 * B := by
  refine iSup_le fun β => ?_
  by_cases hs : s.Nonempty
  · let a i := weightedCurve A (w i) (γ i) β
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
    have ha : (∑ i ∈ s, a i) ≤ (s.card : ℝ≥0∞) * a j :=
      (Finset.sum_le_sum hmax).trans_eq (by simp)
    have hb : a j ^ 2 * β.mod m ≤ B := by
      calc a j ^ 2 * β.mod m =
          (w j : ℝ≥0∞) ^ 2 * (weightedCurve A 1 (γ j) β ^ 2 * β.mod m) := by
            simp [a, weightedCurve, mul_pow, mul_assoc]
        _ ≤ (w j : ℝ≥0∞) ^ 2 * normSq m (weightedCurve A 1 (γ j)) :=
          by gcongr; exact le_normSq m _ β
        _ ≤ B := hB j hj
    calc (∑ i ∈ s, a i) ^ 2 * β.mod m ≤
          ((s.card : ℝ≥0∞) * a j) ^ 2 * β.mod m :=
        by gcongr
      _ = (s.card : ℝ≥0∞) ^ 2 * (a j ^ 2 * β.mod m) := by rw [mul_pow, mul_assoc]
      _ ≤ (s.card : ℝ≥0∞) ^ 2 * B := by gcongr
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
    simp [he]

end Thurston
