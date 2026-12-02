module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A shortest repetition among the classes in a degree-one run (`prop:thick-levy`, Stage 7.2)

In a run of `r` consecutive degree-one arrows (`exists_consecutive_degree_one`) there are `r + 1`
short classes `γ_0, …, γ_r`. Disjointness on one marked surface allows at most `r` distinct
classes, so some class repeats. The paper takes a shortest repetition: `γ_i = γ_{i+g}` with
`g > 0` minimal. Then `γ_i, …, γ_{i+g-1}` are distinct, and with the degree-one arrows they form a
Levy cycle.

**Lemma** (`exists_shortest_repetition`). If `f 0, …, f r` take at most `r` values, there are
`i` and `g > 0` with `i + g ≤ r` and `f i = f (i + g)`, such that `f a ≠ f b` for every other pair
`i ≤ a < b ≤ i + g`.
-/

open Finset

namespace Thurston

/-- **A shortest repetition.** -/
theorem exists_shortest_repetition {β : Type*} [DecidableEq β] (f : ℕ → β) (r : ℕ)
    (h : ((range (r + 1)).image f).card ≤ r) :
    ∃ i g, 0 < g ∧ i + g ≤ r ∧ f i = f (i + g) ∧
      ∀ a b, i ≤ a → a < b → b ≤ i + g → (a, b) ≠ (i, i + g) → f a ≠ f b := by
  classical
  have hex : ∃ g, ∃ i, 0 < g ∧ i + g ≤ r ∧ f i = f (i + g) := by
    have hnot : ¬ Set.InjOn f (range (r + 1) : Set ℕ) := by
      intro hinj
      have := card_image_of_injOn hinj
      rw [card_range] at this
      omega
    simp only [Set.InjOn, not_forall] at hnot
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
    simp only [coe_range, Set.mem_Iio] at hx hy
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨y - x, x, by omega, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hxy⟩
    · exact ⟨x - y, y, by omega, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hxy.symm⟩
  obtain ⟨i, hg0, hle, heq⟩ := Nat.find_spec hex
  refine ⟨i, Nat.find hex, hg0, hle, heq, fun a b hia hab hb hne hfab => ?_⟩
  have hlt : b - a < Nat.find hex := by
    by_contra hcon
    apply hne
    have : b - a = Nat.find hex := by omega
    have h1 : a = i := by omega
    have h2 : b = i + Nat.find hex := by omega
    rw [h1, h2]
  exact Nat.find_min hex hlt ⟨a, by omega, by omega, by rw [Nat.add_sub_cancel' hab.le]; exact hfab⟩

end Thurston
