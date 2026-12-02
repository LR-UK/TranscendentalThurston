module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

@[expose] public section

/-! # Counting arrows of degree greater than one

The final step of `prop:thick-levy` (§6 of the manuscript) uses the following
count. The arrows `h_1, …, h_{k-1}` between the filled components have degrees
`d_j ≥ 1` whose product is at most `D = 4g - 2 + p` (`eq:component-degree`).
At most `⌊log₂ D⌋` of the degrees exceed one. With
`k = 1 + r (1 + ⌊log₂ D⌋)` there are therefore `r` consecutive arrows of
degree one.

Here the arrows are indexed by `i < n` (with `n = k - 1`).
-/

open Finset

namespace Thurston

/-- If degrees `d i ≥ 1` (`i < n`) have product at most `D`, then at most
`⌊log₂ D⌋` of them differ from one. -/
theorem card_filter_ne_one_le_log (d : ℕ → ℕ) {n D : ℕ} (hpos : ∀ i < n, 1 ≤ d i)
    (hprod : ∏ i ∈ range n, d i ≤ D) :
    ((range n).filter (fun i => d i ≠ 1)).card ≤ Nat.log 2 D := by
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc 2 ^ ((range n).filter (fun i => d i ≠ 1)).card
      ≤ ∏ i ∈ (range n).filter (fun i => d i ≠ 1), d i := by
        apply pow_card_le_prod
        intro i hi
        rw [mem_filter, mem_range] at hi
        have := hpos i hi.1
        omega
    _ ≤ ∏ i ∈ range n, d i := by
        apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        intro i hi _
        exact hpos i (mem_range.1 hi)
    _ ≤ D := hprod

/-- **A window of degree-one arrows.** If at most `L` of the indices `i < n`
have `d i ≠ 1` and `r (L + 1) ≤ n`, then some `r` consecutive indices below
`n` all have `d i = 1`. -/
theorem exists_window_eq_one (d : ℕ → ℕ) {n r L : ℕ} (hn : r * (L + 1) ≤ n)
    (hfew : ((range n).filter (fun i => d i ≠ 1)).card ≤ L) :
    ∃ a, a + r ≤ n ∧ ∀ i, a ≤ i → i < a + r → d i = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, by omega, fun i _ hi => absurd hi (by omega)⟩
  by_contra h
  push Not at h
  have hw : ∀ j, j < L + 1 → ∃ i, j * r ≤ i ∧ i < j * r + r ∧ d i ≠ 1 := by
    intro j hj
    obtain ⟨i, h1, h2, h3⟩ := h (j * r) (by nlinarith)
    exact ⟨i, h1, h2, h3⟩
  choose! g hg1 hg2 hg3 using hw
  have hcard : (range (L + 1)).card ≤ ((range n).filter (fun i => d i ≠ 1)).card := by
    apply card_le_card_of_injOn g
    · intro j hj
      rw [coe_range, Set.mem_Iio] at hj
      rw [coe_filter, Set.mem_ofPred_eq, mem_range]
      refine ⟨?_, hg3 j hj⟩
      have := hg2 j hj
      nlinarith
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [coe_range, Set.mem_Iio] at hj₁ hj₂
      have e₁ : g j₁ / r = j₁ :=
        Nat.div_eq_of_lt_le (hg1 j₁ hj₁) (by have := hg2 j₁ hj₁; rw [Nat.add_mul]; omega)
      have e₂ : g j₂ / r = j₂ :=
        Nat.div_eq_of_lt_le (hg1 j₂ hj₂) (by have := hg2 j₂ hj₂; rw [Nat.add_mul]; omega)
      rw [← e₁, ← e₂, heq]
  rw [card_range] at hcard
  omega

/-- **The degree count of `prop:thick-levy`.** Let `k = 1 + r (1 + ⌊log₂ D⌋)`
and let the `k - 1` arrows have degrees `d i ≥ 1` (`i < k - 1`) with product at
most `D`. Then `r` consecutive arrows have degree one. -/
theorem exists_consecutive_degree_one (d : ℕ → ℕ) {r D : ℕ}
    (hpos : ∀ i < r * (1 + Nat.log 2 D), 1 ≤ d i)
    (hprod : ∏ i ∈ range (r * (1 + Nat.log 2 D)), d i ≤ D) :
    ∃ a, a + r ≤ r * (1 + Nat.log 2 D) ∧ ∀ i, a ≤ i → i < a + r → d i = 1 :=
  exists_window_eq_one d (L := Nat.log 2 D) (by rw [Nat.add_comm]) (card_filter_ne_one_le_log d hpos hprod)

end Thurston
