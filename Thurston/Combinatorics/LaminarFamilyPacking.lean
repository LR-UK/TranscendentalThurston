module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # The count of nested and disjoint mark sets on a sphere -/

open Finset
open scoped BigOperators

namespace Thurston

/-- A family of distinct proper subsets, each of size at least two,
that are pairwise nested or disjoint has at most two fewer members
than the ground set has elements. -/
theorem laminar_family_card_add_two_le
    {X : Type*} (A : Finset X) (F : Finset (Finset X)) (hA : 2 ≤ A.card)
    (hS : ∀ B ∈ F, B ⊂ A) (hB : ∀ B ∈ F, 2 ≤ B.card)
    (hLam : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C) :
    F.card + 2 ≤ A.card := by
  classical
  suffices h : ∀ n : ℕ, ∀ A : Finset X, A.card = n → 2 ≤ A.card →
      ∀ F : Finset (Finset X),
      (∀ B ∈ F, B ⊂ A) → (∀ B ∈ F, 2 ≤ B.card) →
      (∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C) → F.card + 2 ≤ A.card by
    exact h A.card A rfl hA F hS hB hLam
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn hA F hS hB hLam
    by_cases hf : F.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hf]
      simpa using hA
    let M := F.filter fun C => ∀ D ∈ F, ¬ C ⊂ D
    have hMF : M ⊆ F := fun _ h => (mem_filter.1 h).1
    have hMax (C : Finset X) (hC : C ∈ F) : ∃ B ∈ M, C ⊆ B := by
      let T := F.filter fun B => C ⊆ B
      have hT : T.Nonempty := ⟨C, mem_filter.2 ⟨hC, Subset.rfl⟩⟩
      obtain ⟨B, hBT, hBmax⟩ := exists_max_image T Finset.card hT
      obtain ⟨hBF, hCB⟩ := mem_filter.1 hBT
      refine ⟨B, mem_filter.2 ⟨hBF, ?_⟩, hCB⟩
      intro D hDF hBD
      have hDT : D ∈ T := mem_filter.2 ⟨hDF, hCB.trans hBD.1⟩
      exact (Finset.card_lt_card hBD).not_ge (hBmax D hDT)
    have hMd : (M : Set (Finset X)).PairwiseDisjoint id := by
      intro B hBM C hCM hBC
      change Disjoint B C
      have hBM' := (mem_filter.1 hBM).2
      have hCM' := (mem_filter.1 hCM).2
      rcases hLam B (hMF hBM) C (hMF hCM) with h | h | h
      · exact (hBM' C (hMF hCM) ((ssubset_iff_subset_ne).2 ⟨h, hBC⟩)).elim
      · exact (hCM' B (hMF hBM) ((ssubset_iff_subset_ne).2 ⟨h, hBC.symm⟩)).elim
      · exact h
    let under (B : Finset X) := F.filter fun C => C ⊆ B
    have hUn : M.biUnion under = F := by
      ext C
      constructor
      · intro hC
        obtain ⟨B, _, hCB⟩ := mem_biUnion.1 hC
        exact (mem_filter.1 hCB).1
      · intro hC
        obtain ⟨B, hBM, hCB⟩ := hMax C hC
        exact mem_biUnion.2 ⟨B, hBM, mem_filter.2 ⟨hC, hCB⟩⟩
    have hUnderDisj : (M : Set (Finset X)).PairwiseDisjoint under := by
      intro B hBM C hCM hBC
      apply disjoint_left.2
      intro D hDB hDC
      obtain ⟨hDF, hDB'⟩ := mem_filter.1 hDB
      have hDC' := (mem_filter.1 hDC).2
      have hDpos : 0 < D.card := by have := hB D hDF; omega
      obtain ⟨x, hx⟩ := card_pos.1 hDpos
      exact disjoint_left.1 (hMd hBM hCM hBC) (hDB' hx) (hDC' hx)
    have hUnder (B : Finset X) (hBM : B ∈ M) : (under B).card + 1 ≤ B.card := by
      let U := (under B).erase B
      have hBF := hMF hBM
      have hSmall : B.card < n := hn ▸ Finset.card_lt_card (hS B hBF)
      have hUF : U ⊆ F := fun _ hC => (mem_filter.1 (mem_of_mem_erase hC)).1
      have hk := ih B.card hSmall B rfl (hB B hBF) U
        (fun C hC => Finset.ssubset_iff_subset_ne.2
          ⟨(mem_filter.1 (mem_of_mem_erase hC)).2, ne_of_mem_erase hC⟩)
        (fun C hC => hB C (hUF hC))
        (fun C hC D hD => hLam C (hUF hC) D (hUF hD))
      have hdel : U.card + 1 = (under B).card :=
        card_erase_add_one (mem_filter.2 ⟨hBF, Subset.rfl⟩)
      omega
    have hsum : F.card + M.card ≤ ∑ B ∈ M, B.card := by
      have he := card_biUnion hUnderDisj
      rw [hUn] at he
      have he' := sum_le_sum hUnder
      rw [sum_add_distrib, ← he] at he'
      simpa using he'
    have hCovered : M.biUnion id ⊆ A := by
      intro x hx
      obtain ⟨B, hBM, hxB⟩ := mem_biUnion.1 hx
      exact (hS B (hMF hBM)).1 hxB
    have hTotal : (∑ B ∈ M, B.card) ≤ A.card := by
      exact (card_biUnion hMd).symm.trans_le (card_le_card hCovered)
    by_cases hm : 2 ≤ M.card
    · omega
    · obtain ⟨C, hCF⟩ := hf
      obtain ⟨B, hBM, -⟩ := hMax C hCF
      have hMpos := card_pos.2 ⟨B, hBM⟩
      have hMone : M.card = 1 := by omega
      have hMs : M = {B} := (eq_singleton_iff_unique_mem.2 ⟨hBM, fun C hCM => by
        by_contra hne
        have : 2 ≤ M.card := one_lt_card.2 ⟨B, hBM, C, hCM, Ne.symm hne⟩
        omega⟩)
      have hBl := card_lt_card (hS B (hMF hBM))
      rw [hMs, sum_singleton, card_singleton] at hsum
      omega

end Thurston
