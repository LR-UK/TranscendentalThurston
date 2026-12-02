module

public import Thurston.Combinatorics.DegreeCount
public import Thurston.Combinatorics.ShortestRepetition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Closing steps of `prop:thick-levy` (Stage 7.2)

**Combinatorial assembly** (`exists_levy_cycle_indices`). Let `k = 1 + r(1 + ⌊log₂ D⌋)`. There are
`k - 1` arrows of degrees `d_j ≥ 1` with product at most `D` (`eq:component-degree`). Suppose that
among any `r + 1` consecutive classes `γ_a, …, γ_{a+r}` at most `r` are distinct: these are
pairwise disjoint essential classes on one marked surface, and there are at most `r = 3g - 3 + p`
of them. Then there are `i` and `g > 0` with
- `γ_i = γ_{i+g}`;
- `γ_i, …, γ_{i+g-1}` distinct;
- every arrow between `i` and `i + g` of degree one.
These are the data of a Levy cycle ("The arrows in a shortest segment between two equal classes
give the required Levy cycle").

**Arithmetic of `eq:common-flat`** (`flat_length_le`). From
- `ℓ ≤ e^t i(G,β) + e^{-t} i(F,β)`,
- the intersection inequalities `i(G,β) ≤ √C e^{-t} / √M` and `i(F,β) ≤ e^t N₀ / √M` (with
  `M = Mod_{Y_t}(β)`),
we get `ℓ ≤ (√C + N₀)/√M`. The inequality `i(F,β)² Mod(β) ≤ N(F)²` holds by definition of `N`
(`le_normSq`); the factors `e^{∓t}` come from the ray bound and from the Lipschitz bound
`normSq_le_exp_teichDist`.
-/

open Finset

namespace Thurston

/-- **The combinatorial assembly of the Levy cycle.** -/
theorem exists_levy_cycle_indices {β : Type*} [DecidableEq β] (d : ℕ → ℕ) (γ : ℕ → β)
    {r D : ℕ} (hpos : ∀ i < r * (1 + Nat.log 2 D), 1 ≤ d i)
    (hprod : ∏ i ∈ range (r * (1 + Nat.log 2 D)), d i ≤ D)
    (hfew : ∀ a, ((range (r + 1)).image fun t => γ (a + t)).card ≤ r) :
    ∃ i g, 0 < g ∧ i + g ≤ r * (1 + Nat.log 2 D) ∧ γ i = γ (i + g) ∧
      (∀ j, i ≤ j → j < i + g → d j = 1) ∧
      ∀ a b, i ≤ a → a < b → b ≤ i + g → (a, b) ≠ (i, i + g) → γ a ≠ γ b := by
  obtain ⟨a, har, hdeg⟩ := exists_consecutive_degree_one d hpos hprod
  obtain ⟨i', g, hg, hig, heq, hdist⟩ :=
    exists_shortest_repetition (fun t => γ (a + t)) r (hfew a)
  refine ⟨a + i', g, hg, by omega, by simpa [add_assoc] using heq, fun j hj1 hj2 => hdeg j
    (by omega) (by omega), fun x y hx hxy hy hne => ?_⟩
  have h := hdist (x - a) (y - a) (by omega) (by omega) (by omega) (by
    intro h; apply hne
    simp only [Prod.mk.injEq] at h ⊢
    constructor <;> omega)
  rwa [Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega)] at h

/-- **The arithmetic of `eq:common-flat`.** -/
theorem flat_length_le {ℓ iG iF t C N₀ M : ℝ} (hM : 0 < M)
    (hℓ : ℓ ≤ Real.exp t * iG + Real.exp (-t) * iF)
    (hG : iG ≤ Real.sqrt C * Real.exp (-t) / Real.sqrt M)
    (hF : iF ≤ Real.exp t * N₀ / Real.sqrt M) :
    ℓ ≤ (Real.sqrt C + N₀) / Real.sqrt M := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have h1 : Real.exp t * iG ≤ Real.sqrt C / Real.sqrt M := by
    calc Real.exp t * iG ≤ Real.exp t * (Real.sqrt C * Real.exp (-t) / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left hG (Real.exp_pos t).le
      _ = Real.sqrt C / Real.sqrt M := by
          rw [mul_div_assoc', mul_comm (Real.sqrt C), ← mul_assoc, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, one_mul]
  have h2 : Real.exp (-t) * iF ≤ N₀ / Real.sqrt M := by
    calc Real.exp (-t) * iF ≤ Real.exp (-t) * (Real.exp t * N₀ / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
      _ = N₀ / Real.sqrt M := by
          rw [mul_div_assoc', ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [add_div]
  linarith

end Thurston
