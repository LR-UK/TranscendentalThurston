module

public import Thurston.Levy.LimitingPartitionRepresentatives
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Marked triples retained by the limiting chart representatives -/

open Set Function

namespace Thurston

/-- Three distinct positions include a label outside any prescribed pair
of positions in that chart. -/
theorem exists_marked_position_off_two_of_injective_triple
    {J X : Type*} (u : J → X) (t : Fin 3 → J) (ht : Injective (u ∘ t)) (s r : X) :
    ∃ j, u j ≠ s ∧ u j ≠ r := by
  by_contra! h
  have h₀₁ : u (t 0) ≠ u (t 1) := fun e => (by decide : (0 : Fin 3) ≠ 1) (ht e)
  have h₀₂ : u (t 0) ≠ u (t 2) := fun e => (by decide : (0 : Fin 3) ≠ 2) (ht e)
  have h₁₂ : u (t 1) ≠ u (t 2) := fun e => (by decide : (1 : Fin 3) ≠ 2) (ht e)
  have H (j : J) : u j = s ∨ u j = r := by
    by_cases hj : u j = s
    · exact Or.inl hj
    · exact Or.inr (h j hj)
  rcases H (t 0) with h₀ | h₀ <;> rcases H (t 1) with h₁ | h₁ <;>
    rcases H (t 2) with h₂ | h₂ <;> simp_all

/-- Choosing one chart for each limiting partition retains a chart
separating each labelled triple. -/
theorem exists_chart_separating_triple_of_limiting_representatives
    {J X : Type*} (u : (Fin 3 ↪ J) → J → X)
    (htr : ∀ t, Injective (u t ∘ t))
    (W : Finset (Fin 3 ↪ J))
    (hW : ∀ t, ∃ v ∈ W, (limitingPartitionSetoid u).r t v)
    (i j k : J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ v : ↥(W : Set (Fin 3 ↪ J)),
      u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k := by
  let f : Fin 3 → J := ![i, j, k]
  have hf : Injective f := by
    intro s t he
    fin_cases s <;> fin_cases t <;> simp_all [f]
  let t : Fin 3 ↪ J := ⟨f, hf⟩
  obtain ⟨v, hv, hr⟩ := hW t
  refine ⟨⟨v, hv⟩, ?_, ?_, ?_⟩
  · intro he
    exact (by decide : (0 : Fin 3) ≠ 1) (htr t ((hr i j).2 he))
  · intro he
    exact (by decide : (0 : Fin 3) ≠ 2) (htr t ((hr i k).2 he))
  · intro he
    exact (by decide : (1 : Fin 3) ≠ 2) (htr t ((hr j k).2 he))

end Thurston
