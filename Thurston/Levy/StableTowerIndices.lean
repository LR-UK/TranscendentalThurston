module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

/-! # Indices of the raw, projected and successive cap levels -/

namespace Thurston

/-- The raw level comes first, followed by the projected level and then
one level for each iterate of the original map. -/
def withBotIicLevel (k : ℕ) : Fin (k + 2) → WithBot (Set.Iic k) :=
  Fin.cases ⊥ fun j => ((⟨j.val, Nat.lt_succ_iff.mp j.isLt⟩ : Set.Iic k) : WithBot (Set.Iic k))

theorem monotone_withBotIicLevel (k : ℕ) : Monotone (withBotIicLevel k) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact bot_le
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (Nat.not_succ_le_zero _ hij).elim
    | succ j => exact WithBot.coe_le_coe.2 (Nat.le_of_succ_le_succ hij)

/-- Every terminal cap has a well-defined antecedent at each lower
level of a finite covering tower. -/
theorem exists_cap_ancestor_indices
    {n : ℕ} {I : Fin (n + 1) → Type*}
    (κ : ∀ j : Fin n, I j.succ → I j.castSucc) (iTop : I (Fin.last n)) :
    ∃ i : ∀ j, I j, i (Fin.last n) = iTop ∧ ∀ j, i j.castSucc = κ j (i j.succ) := by
  exact ⟨Fin.reverseInduction iTop κ, Fin.reverseInduction_last, Fin.reverseInduction_castSucc⟩

end Thurston
