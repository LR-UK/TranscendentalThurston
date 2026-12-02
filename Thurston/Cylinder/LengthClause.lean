module

public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-! # The length clause by contradiction (assembly, step L6)

The length clause of `CylinderDensityHyp` is proved by contradiction over sequences: if it failed,
there would be times `t_n → ∞` and admissible testing circles of transferred length `< 1 - δ`
(Fubini: the bad set has positive measure, the admissible circles have full measure), and the limit
argument (cases (e), (f), (g)) rules these out.

* `eventually_of_no_bad_seq`: no bad sequence ⇒ eventually no bad object.
* `exists_bad_admissible`: a failing a.e. statement has a bad admissible witness.
* `length_clause_of_no_bad_seq`: the clause (T before the annulus) from the absence of bad sequences.
-/

open Filter MeasureTheory

namespace Thurston

/-- **No bad sequence ⇒ eventually good.** If no sequence of times `t_n ≥ n` carries bad objects,
then from some time on there is none. -/
theorem eventually_of_no_bad_seq {β : ℝ → Type*} {Bad : ∀ t, β t → Prop}
    (h : ∀ (t : ℕ → ℝ) (x : ∀ n, β (t n)), (∀ n : ℕ, (n : ℝ) ≤ t n) → (∀ n, Bad (t n) (x n)) →
      False) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ x : β t, ¬ Bad t x := by
  by_contra hcon
  push Not at hcon
  choose t ht x hx using fun n : ℕ => hcon n
  exact h t x ht hx

/-- **A failing a.e. statement has a bad admissible witness.** -/
theorem exists_bad_admissible {α : Type*} [MeasurableSpace α] {μ : Measure α} {Good Adm : α → Prop}
    (hbad : ¬ ∀ᵐ s ∂μ, Good s) (hadm : ∀ᵐ s ∂μ, Adm s) : ∃ s, Adm s ∧ ¬ Good s := by
  by_contra hcon
  push Not at hcon
  exact hbad (hadm.mono fun s hs => hcon s hs)


/-- **The length clause from the absence of bad sequences** (step (L-b)): if no sequence of times
`t_n ≥ n`, annuli with the core property and admissible bad parameters exists, then from some time
on every annulus with the core property has a.e. good parameters. The time `T` is chosen before the
annulus, as in `CylinderDensityHyp`. -/
theorem length_clause_of_no_bad_seq {β : ℝ → Type*} {Core : ∀ t, β t → Prop}
    {μ : ∀ t, β t → Measure ℝ} {Good Adm : ∀ t, β t → ℝ → Prop}
    (hadm : ∀ t (A : β t), ∀ᵐ s ∂(μ t A), Adm t A s)
    (h : ∀ (t : ℕ → ℝ) (A : ∀ n, β (t n)) (s : ℕ → ℝ), (∀ n : ℕ, (n : ℝ) ≤ t n) →
      (∀ n, Core _ (A n)) → (∀ n, Adm _ (A n) (s n)) → (∀ n, ¬ Good _ (A n) (s n)) → False) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ A : β t, Core t A → ∀ᵐ s ∂(μ t A), Good t A s := by
  by_contra hcon
  push Not at hcon
  choose t ht A hA hbad using fun n : ℕ => hcon n
  choose s hs hsg using fun n => exists_bad_admissible (hbad n) (hadm (t n) (A n))
  exact h t A s ht hA hs fun n => not_not.1 (hsg n)
end Thurston
