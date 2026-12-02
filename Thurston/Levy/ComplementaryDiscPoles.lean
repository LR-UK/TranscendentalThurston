module

public import Thurston.Levy.QuadraticZeroBound

@[expose] public section

/-! # Counting the marked poles in candidate complementary discs -/

open Set

namespace Thurston

/-- A simple pole at a cap with disc complement forces a marked pole in
that complementary disc by the boundary turning identity. -/
theorem exists_marked_pole_of_simple_cap_disc
    {X : Type*} (A P : Finset X) (ord : X → ℤ)
    (hmark : ∀ x ∈ P, ord x < 0 → x ∈ A)
    (hturn : (1 : ℤ) = 2 + ∑ x ∈ P, ord x) :
    ∃ x ∈ P, x ∈ A ∧ ord x < 0 := by
  by_contra! hn
  have hnn : ∀ x ∈ P, 0 ≤ ord x := by
    intro x hx
    by_contra! h
    exact (not_lt_of_ge (hn x hx (hmark x hx h))) h
  linarith [Finset.sum_nonneg hnn]

/-- A genus-zero filled component has at least four simple-pole caps.
If its bordered core lay in a disc with at most one mark, at most one
pole cap could bound the outer boundary; every other pole cap would
force a distinct marked pole in an inner complementary disc. The
following count excludes that configuration. -/
theorem false_of_four_simple_caps_in_one_marked_disc
    {I X : Type*} (P outer : Finset I) (A : Finset X) (discPoints : I → Finset X)
    (ord : X → ℤ) (hP : 4 ≤ P.card) (houter : outer.card ≤ 1) (hA : A.card ≤ 1)
    (hmark : ∀ i ∈ P, i ∉ outer → ∀ x ∈ discPoints i, ord x < 0 → x ∈ A)
    (hturn : ∀ i ∈ P, i ∉ outer → (1 : ℤ) = 2 + ∑ x ∈ discPoints i, ord x)
    (hdisj : ∀ i ∈ P, i ∉ outer → ∀ j ∈ P, j ∉ outer → i ≠ j →
      Disjoint (discPoints i) (discPoints j)) : False := by
  classical
  let Q := P \ outer
  have hQ : 3 ≤ Q.card := by
    have hcard : P.card ≤ Q.card + outer.card := by
      calc
        P.card ≤ (Q ∪ outer).card := Finset.card_le_card (by
          intro i hi
          by_cases h : i ∈ outer
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hi, h⟩))
        _ ≤ Q.card + outer.card := Finset.card_union_le _ _
    omega
  have hx (i : Q) : ∃ x ∈ discPoints i, x ∈ A := by
    have hi := Finset.mem_sdiff.1 i.2
    obtain ⟨x, hx, hAx, -⟩ := exists_marked_pole_of_simple_cap_disc
      A (discPoints i) ord (hmark i hi.1 hi.2) (hturn i hi.1 hi.2)
    exact ⟨x, hx, hAx⟩
  choose x hxD hxA using hx
  let e : Q → A := fun i => ⟨x i, hxA i⟩
  have he : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    by_contra hij
    have hi := Finset.mem_sdiff.1 i.2
    have hj := Finset.mem_sdiff.1 j.2
    have hd := Finset.disjoint_left.1 (hdisj i hi.1 hi.2 j hj.1 hj.2 hij)
    have heq : x i = x j := congrArg (fun a : A => (a : X)) h
    exact hd (hxD i) (heq.symm ▸ hxD j)
  have hcard : Q.card ≤ A.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he
  omega

end Thurston
