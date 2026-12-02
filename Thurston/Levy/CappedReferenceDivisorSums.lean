module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Transport and partition of the finite divisor sums in the index formula -/

open Set Function
open scoped BigOperators

noncomputable section

namespace Thurston

open scoped Classical

/-- Pulling a finite divisor back along an injection preserves its
order sum on the corresponding region. -/
theorem sum_finsupp_comapDomain_on_region {X Y : Type*} (D : Y →₀ ℤ)
    (f : X → Y) (hf : Injective f) (R : Set X) :
    (∑ x ∈ (D.comapDomain f hf.injOn).support.filter (fun x => x ∈ R),
      D.comapDomain f hf.injOn x) =
    ∑ y ∈ D.support.filter (fun y => y ∈ f '' R), D y := by
  classical
  let e : X ↪ Y := ⟨f, hf⟩
  have hMap : ((D.comapDomain f hf.injOn).support.filter (fun x => x ∈ R)).map e =
      D.support.filter (fun y => y ∈ f '' R) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
    constructor
    · rintro ⟨x, ⟨hD, hR⟩, rfl⟩
      exact ⟨hD, x, hR, rfl⟩
    · rintro ⟨hD, x, hR, rfl⟩
      exact ⟨x, ⟨hD, hR⟩, rfl⟩
  rw [← hMap, Finset.sum_map]
  simp only [e, Finsupp.comapDomain_apply, Function.Embedding.coeFn_mk]

/-- The sum of the difference of two divisors can be taken on the
union of their supports. -/
theorem sum_finsupp_sub_on_union_support {X : Type*} (P Q : X →₀ ℤ) (R : Set X) :
    (∑ x ∈ (P.support ∪ Q.support).filter (fun x => x ∈ R), (P x - Q x)) =
      (∑ x ∈ P.support.filter (fun x => x ∈ R), P x) -
        ∑ x ∈ Q.support.filter (fun x => x ∈ R), Q x := by
  classical
  rw [Finset.sum_sub_distrib]
  congr 1
  · symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)
    intro x hx hnot
    apply Finsupp.notMem_support_iff.1
    exact fun h => hnot (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hx).2⟩)
  · symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right)
    intro x hx hnot
    apply Finsupp.notMem_support_iff.1
    exact fun h => hnot (Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hx).2⟩)

/-- A finite order sum splits into the orders on a pairwise disjoint
family of caps and on their complement. -/
theorem sum_finite_compl_and_disjoint_parts {I X : Type*} [Fintype I]
    (P : Finset X) (v : X → ℤ) (S : I → Set X)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    (∑ x ∈ P, v x) =
      (∑ x ∈ P.filter (fun x => x ∉ ⋃ i, S i), v x) +
        ∑ i, ∑ x ∈ P.filter (fun x => x ∈ S i), v x := by
  classical
  let T (i : I) := P.filter (fun x => x ∈ S i)
  have hDT : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint T := by
    intro i hi j hj hij
    apply Finset.disjoint_left.2
    intro x hx hy
    exact Set.disjoint_left.1 (hS hij) (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have hU : P.filter (fun x => x ∈ ⋃ i, S i) = Finset.univ.biUnion T := by
    ext x
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, mem_iUnion]
    exact ⟨fun ⟨hP, i, hi⟩ => ⟨i, hP, hi⟩, fun ⟨i, hP, hi⟩ => ⟨hP, i, hi⟩⟩
  rw [← Finset.sum_biUnion hDT, ← hU, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not P (fun x => x ∈ ⋃ i, S i) v).symm

end Thurston
