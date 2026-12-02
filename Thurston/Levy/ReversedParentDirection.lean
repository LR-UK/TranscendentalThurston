module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.WellFounded

@[expose] public section

/-! # A reversed edge for directions on a rooted tree -/

open Function
namespace Thurston

/-- If each vertex points to one of its neighbours in a rooted tree,
a pair of neighbours point to each other. The rank measures ascent
towards the root. -/
theorem exists_reversed_parent_direction {V : Type*}
    (root : V) (p d : V → V) (rank : V → ℕ)
    (hRank : ∀ v, v ≠ root → rank v < rank (p v))
    (hDir : ∀ v, (v ≠ root ∧ d v = p v) ∨ (d v ≠ root ∧ p (d v) = v)) :
    ∃ v, d (d v) = v := by
  by_contra! hno
  let z (n : ℕ) := d^[n] root
  have hz (n : ℕ) : z (n + 1) = d (z n) := Function.iterate_succ_apply' d n root
  have he (n : ℕ) : z (n + 1) ≠ root ∧ p (z (n + 1)) = z n := by
    induction n with
    | zero =>
        have hroot : z 0 = root := rfl
        rw [hz, hroot]
        rcases hDir root with h | h
        · exact (h.1 rfl).elim
        · exact h
    | succ n ih =>
        rw [hz (n + 1)]
        rcases hDir (z (n + 1)) with h | h
        · exfalso
          exact hno (z n) (by rw [← hz n, h.2, ih.2])
        · exact h
  have hR (n : ℕ) : rank (z (n + 1)) < rank (z n) := (he n).2 ▸ hRank _ (he n).1
  have hB (n : ℕ) : n + rank (z n) ≤ rank root := by
    induction n with
    | zero => exact Nat.zero_add _ ▸ le_rfl
    | succ n ih =>
        have hd := hR n
        omega
  have hn := hB (rank root + 1)
  omega

end Thurston
