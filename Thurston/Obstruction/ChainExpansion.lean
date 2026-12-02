module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! # Matrix powers as sums over chains (Option 3, Stage 5.4)

Proof of `thm:cylinder-obstruction`: the lift sum at depth `k` is identified with `(T^k m)_α`,
where `T` is the one-step Thurston matrix. If `T_{αβ}` is the sum of `1/deg` over the one-step
lifts of `β` in class `α`, then distributing products over sums expresses `(T^{k+1})_{ij}` as the
sum, over chains `i = p₀, p₁, …, p_{k+1} = j` of classes, of the products of one-step weights.
Covering degrees multiply along chains, so this is the sum over depth-`(k+1)` lifts.

**Lemma** (`pow_succ_apply_eq_sum_chains`).
  `(T^{k+1}) i j = ∑_{v : Fin k → ι} ∏_{m < k+1} T (p m) (p (m+1))`,
with `p = (i, v₀, …, v_{k-1}, j)`. This is the weighted analogue of Mathlib's
`adjMatrix_pow_apply_eq_card_walk`.
-/

open Finset

namespace Thurston

universe u v

variable {ι : Type u} {R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- The chain `i, v₀, …, v_{k-1}, j`. -/
def chainPath {k : ℕ} (i : ι) (v : Fin k → ι) (j : ι) : Fin (k + 2) → ι :=
  Fin.cons i (Fin.snoc v j)

/-- The weight of a chain: the product of the one-step weights along it. -/
def chainWeight (T : Matrix ι ι R) {k : ℕ} (i : ι) (v : Fin k → ι) (j : ι) : R :=
  ∏ m : Fin (k + 1), T (chainPath i v j m.castSucc) (chainPath i v j m.succ)

omit [Fintype ι] [DecidableEq ι] in
theorem chainWeight_zero (T : Matrix ι ι R) (i : ι) (v : Fin 0 → ι) (j : ι) :
    chainWeight T i v j = T i j := by
  simp [chainWeight, chainPath, Fin.snoc]

omit [Fintype ι] [DecidableEq ι] in
theorem chainWeight_cons (T : Matrix ι ι R) {k : ℕ} (i a : ι) (w : Fin k → ι) (j : ι) :
    chainWeight T i (Fin.cons a w) j = T i a * chainWeight T a w j := by
  have hP : chainPath i (Fin.cons a w) j = Fin.cons i (chainPath a w j) := by
    simp only [chainPath, ← Fin.cons_snoc_eq_snoc_cons]
  unfold chainWeight
  rw [hP, Fin.prod_univ_succ]
  congr 1

/-- **Matrix powers as sums over chains.** -/
theorem pow_succ_apply_eq_sum_chains (T : Matrix ι ι R) (k : ℕ) (i j : ι) :
    (T ^ (k + 1)) i j = ∑ v : Fin k → ι, chainWeight T i v j := by
  induction k generalizing i with
  | zero =>
    simp [chainWeight_zero]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, chainWeight_cons]

section LiftChains

open scoped ENNReal

/-- A chain records one choice of lift at each step, with the intermediate class. The
one-step lift types may be infinite. -/
def LiftChain (L : ι → ι → Type v) : ℕ → ι → ι → Type (max u v)
  | 0, i, j => ULift.{max u v} (PLift (i = j))
  | k + 1, i, j => Σ a : ι, L i a × LiftChain L k a j

/-- The weight of a chain of individual lifts is the product of their weights. -/
noncomputable def liftChainWeight {L : ι → ι → Type*} (w : ∀ i j, L i j → ℝ≥0∞) :
    (k : ℕ) → (i j : ι) → LiftChain L k i j → ℝ≥0∞
  | 0, _, _, _ => 1
  | k + 1, i, j, ⟨a, l, rest⟩ => w i a l * liftChainWeight w k a j rest

/-- The power of the matrix of one-step lift sums is the sum over all chains of
individual lifts. Nonnegative summation allows infinitely many choices at each step. -/
theorem tsum_liftChainWeight_eq_pow {L : ι → ι → Type*}
    (w : ∀ i j, L i j → ℝ≥0∞) (k : ℕ) (i j : ι) :
    let T : Matrix ι ι ℝ≥0∞ := fun a b => ∑' l : L a b, w a b l
    (∑' c : LiftChain L k i j, liftChainWeight w k i j c) = (T ^ k) i j := by
  intro T
  induction k generalizing i with
  | zero =>
    by_cases h : i = j
    · subst j
      letI : Unique (LiftChain L 0 i i) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun z => by
        rcases z with ⟨⟨hz⟩⟩
        rfl⟩
      simp [liftChainWeight]
    · letI : IsEmpty (LiftChain L 0 i j) := ⟨fun z => h z.down.down⟩
      simp [Matrix.one_apply, h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    change (∑' c : Σ a : ι, L i a × LiftChain L k a j,
      w i c.1 c.2.1 * liftChainWeight w k c.1 j c.2.2) = _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih a]
    rw [ENNReal.tsum_mul_right]

end LiftChains

end Thurston
