module

public import Thurston.Obstruction.LevyDescendants
public import Thurston.Combinatorics.ShortestRepetition

@[expose] public section

/-! # Cyclically ordered Levy curves -/

open Set Function SurfaceDynamics
open scoped Classical

noncomputable section

namespace Thurston

/-- The previous index of a cyclic list. -/
def cyclicPredecessor {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.1 = 0 then ⟨n - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)

/-- Distinct, disjoint essential marked classes with a cyclic sequence
of one-step lifts of degree one. -/
def HasLevyCycle : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : Fin n → CurveRep A,
    Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)) ∧
      IsLevyFamily hA c cyclicPredecessor

/-- Follow a degree-one predecessor in a finite nonempty family until
the first repetition. A shortest repeat gives a cycle with distinct
classes in the original marking. -/
theorem hasLevyCycle_of_degree_one_predecessors
    {ι : Type*} (c : ι → CurveRep A) (V : Finset ι) (hV : V.Nonempty)
    (hinj : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hdisj : ∀ i j, loopInt (c i).loop (c j).loop = 0)
    (hpred : ∀ j ∈ V, ∃ i ∈ V,
      ∃ L : GeometricLiftsInClass hA 1 (c i) (c j), L.1.choose.degree = 1) :
    HasLevyCycle hA := by
  classical
  let prev (j : V) : V := ⟨(hpred j j.2).choose, (hpred j j.2).choose_spec.1⟩
  have hlift (j : V) : ∃ L : GeometricLiftsInClass hA 1 (c (prev j).1) (c j.1),
      L.1.choose.degree = 1 := (hpred j j.2).choose_spec.2
  let v₀ : V := ⟨hV.choose, hV.choose_spec⟩
  let walk (k : ℕ) : V := prev^[k] v₀
  have hwalk (k : ℕ) : walk (k + 1) = prev (walk k) := iterate_succ_apply' _ _ _
  let r := Fintype.card V
  have hr : ((Finset.range (r + 1)).image walk).card ≤ r := Finset.card_le_univ _
  obtain ⟨a, n, hn, -, hret, hdistinct⟩ := exists_shortest_repetition walk r hr
  let b (j : Fin n) := c (walk (a + j.1)).1
  have hb : Injective (fun i => (Quotient.mk _ (b i) : SimpleClass A)) := by
    intro i j h
    have hw : walk (a + i.1) = walk (a + j.1) := Subtype.ext (hinj h)
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (hdistinct _ _ (by omega) (by omega) (by omega) (by
        intro he
        have h2 := congrArg Prod.snd he
        omega) hw).elim
    · exact he
    · exact (hdistinct _ _ (by omega) (by omega) (by omega) (by
        intro he
        have h2 := congrArg Prod.snd he
        omega) hw.symm).elim
  refine ⟨n, hn, b, hb, ⟨fun i j => hdisj _ _, fun j => ?_⟩⟩
  have hp : prev (walk (a + (cyclicPredecessor j).1)) = walk (a + j.1) := by
    rw [← hwalk]
    by_cases he : j.1 = 0
    · have hc : (cyclicPredecessor j).1 = n - 1 := by
        unfold cyclicPredecessor
        rw [dite_eq_left he]
      have hidx : a + (cyclicPredecessor j).1 + 1 = a + n := by rw [hc]; omega
      rw [hidx, he, Nat.add_zero, hret]
    · have hc : (cyclicPredecessor j).1 = j.1 - 1 := by
        unfold cyclicPredecessor
        rw [dite_eq_right he]
      rw [hc]
      congr 1
      omega
  have hL := hlift (walk (a + (cyclicPredecessor j).1))
  rw [hp] at hL
  exact hL

end Thurston
