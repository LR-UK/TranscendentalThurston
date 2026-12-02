module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The order bounds `eq:cap-order` and `∏ d_j ≤ D` (`prop:thick-levy`; Stage 7.2)

Manuscript, "Which boundary circles are essential?": from `eq:cap-turning`
  `∑_{γ_i ⊂ ∂B} (m_i + 2) = 2χ(B) + ∑_{z ∈ int B} ord_z η`,
with `χ(B) ≤ 1`, `m_i ≥ -1` and total order of zeros at most `4g - 4 + p`, one gets
`1 ≤ m_i + 2 ≤ D = 4g - 2 + p` (`eq:cap-order`). Then, with `d_j` the local degrees of the
branched covers `h_j`, the orders satisfy `m_j + 2 = d_j (m_{j-1} + 2)`, so `∏ d_j ≤ D`
(`eq:component-degree`), and `exists_consecutive_degree_one` applies.

* `le_D_of_cap_turning`: the arithmetic step of `eq:cap-order`. Each summand is at least `1`,
  and the sum is at most `2 + (4g - 4 + p)`, so each summand is at most `D`.
* `local_order_pullback`: `d·m + 2(d - 1) + 2 = d (m + 2)`. The pullback of `w^m dw²` by
  `w = z^d` has order `dm + 2(d - 1)`.
* `prod_degree_le`: if `x_{j+1} = d_{j+1} x_j` with `x_0 ≥ 1` and `x_n ≤ D`, then
  `∏ d_j ≤ D`.
-/

open Finset

namespace Thurston

/-- **The arithmetic of `eq:cap-order`.** -/
theorem le_D_of_cap_turning {ι : Type*} (s : Finset ι) (x : ι → ℤ) {χ N g p : ℤ}
    (hx : ∀ i ∈ s, 1 ≤ x i) (hsum : ∑ i ∈ s, x i = 2 * χ + N) (hχ : χ ≤ 1)
    (hN : N ≤ 4 * g - 4 + p) {i : ι} (hi : i ∈ s) : 1 ≤ x i ∧ x i ≤ 4 * g - 2 + p := by
  classical
  refine ⟨hx i hi, ?_⟩
  have hrest : 0 ≤ ∑ j ∈ s.erase i, x j :=
    Finset.sum_nonneg fun j hj => by linarith [hx j (Finset.mem_of_mem_erase hj)]
  have := Finset.add_sum_erase s x hi
  linarith

/-- **Orders under a branched cover of local degree `d`.** -/
theorem local_order_pullback (d m : ℤ) : d * m + 2 * (d - 1) + 2 = d * (m + 2) := by ring

/-- **The product of the local degrees is at most `D`.** -/
theorem prod_degree_le (x d : ℕ → ℕ) {n D : ℕ} (h0 : 1 ≤ x 0)
    (hrec : ∀ j < n, x (j + 1) = d (j + 1) * x j) (htop : x n ≤ D) :
    ∏ j ∈ range n, d (j + 1) ≤ D := by
  have key : ∀ k ≤ n, (∏ j ∈ range k, d (j + 1)) * x 0 = x k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, mul_comm (∏ j ∈ range k, d (j + 1)), mul_assoc, ih (by omega),
        hrec k (by omega), mul_comm]
  calc ∏ j ∈ range n, d (j + 1) ≤ (∏ j ∈ range n, d (j + 1)) * x 0 :=
        Nat.le_mul_of_pos_right _ h0
    _ = x n := key n le_rfl
    _ ≤ D := htop

end Thurston
