module

public import Thurston.Obstruction.UnramifiedPreimageSets
public import Thurston.Obstruction.FourMarkFibreCount

@[expose] public section

/-! # The four-mark unramified-preimage lemma for a finite sphere cover -/

open Finset Function

namespace Thurston

/-- A point in the forward orbit of a critical value. -/
def IsPostcriticalPoint {X : Type*} (f : X → X) (e : X → ℕ) (x : X) : Prop :=
  ∃ (c : X) (n : ℕ), 1 < e c ∧ f^[n] (f c) = x

/-- The excluded orbifold signature in the finite-degree proof. -/
def HasOrbifoldSignature2222 {X : Type*} (f : X → X) (e : X → ℕ) : Prop :=
  ∃ B : Finset X, B.card = 4 ∧ (∀ x, x ∈ B ↔ IsPostcriticalPoint f e x) ∧
    (∀ x, 1 < e x → e x = 2) ∧ ∀ x ∈ B, e x = 1

/-- Given the fibre degree and sphere Riemann–Hurwitz counts, some
positive iterate of a nonexceptional finite sphere cover has an
unmarked unramified preimage over at least one point of every four
marked points. -/
theorem exists_unramified_preimage_outside_marks_of_four
    {X : Type*} (f : X → X) (e : X → ℕ) (A C : Finset X) (d : ℕ) (hd : 2 ≤ d)
    (hf : Surjective f) (hpos : ∀ x, 1 ≤ e x)
    (hA : ∀ x, f x ∉ A → x ∉ A ∧ e x = 1)
    (hC : ∀ x, x ∈ C ↔ 1 < e x)
    (hfibre : ∀ B : Finset X, ∃ D : Finset X,
      (∀ x, x ∈ D ↔ f x ∈ B) ∧ (∑ x ∈ D, e x) = d * B.card)
    (hRH : (∑ x ∈ C, (e x - 1)) = 2 * (d - 1))
    (hex : ¬ HasOrbifoldSignature2222 f e) :
    ∃ m : ℕ, 0 < m ∧ ∀ I : Finset X, I ⊆ A → I.card = 4 →
      ∃ a ∈ I, ∃ x : X, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x := by
  classical
  obtain ⟨m, hm, -, hclosed⟩ := exists_stable_unramified_preimage_set hf hA
  let B := markedWithoutExternalUnramifiedPreimage A f e m
  obtain ⟨D, hD, hdeg⟩ := hfibre B
  obtain ⟨hB, hfour⟩ := four_mark_ramification_count f e B D C d hd hpos hD hC hdeg hRH hclosed
  have hB₃ : B.card ≤ 3 := by
    by_contra! hge
    have hB₄ : B.card = 4 := by omega
    obtain ⟨hc, hb⟩ := hfour hB₄
    have hBforward (x : X) (hx : x ∈ B) : f x ∈ B := ((hb x).1 hx).1
    have hpost (x : X) (hx : IsPostcriticalPoint f e x) : x ∈ B := by
      obtain ⟨c, n, hc', rfl⟩ := hx
      have hC₁ := (hc c ((hC c).2 hc')).1
      induction n with
      | zero => exact hC₁
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hBforward _ ih
    let R := B.filter fun x => ¬ IsPostcriticalPoint f e x
    obtain ⟨D', hD', hD'count⟩ := hfibre R
    have hregular (x : X) (hx : x ∈ D') : e x = 1 := by
      by_contra hn
      have hc' : 1 < e x := lt_of_le_of_ne (hpos x) (fun h => hn h.symm)
      exact (mem_filter.1 ((hD' x).1 hx)).2 ⟨x, 0, hc', rfl⟩
    have hR : D' ⊆ R := by
      intro x hx
      have hfx := mem_filter.1 ((hD' x).1 hx)
      refine mem_filter.2 ⟨hclosed x hfx.1 (hregular x hx), ?_⟩
      rintro ⟨c, n, hc', he⟩
      apply hfx.2
      exact ⟨c, n + 1, hc', by rw [Function.iterate_succ_apply', he]⟩
    have hD'card : D'.card = d * R.card := by
      calc
        _ = ∑ x ∈ D', (1 : ℕ) := by simp
        _ = ∑ x ∈ D', e x := Finset.sum_congr rfl fun x hx => (hregular x hx).symm
        _ = _ := hD'count
    have hRzero : R.card = 0 := by
      have hle := Finset.card_le_card hR
      have hm := Nat.mul_le_mul_right R.card hd
      omega
    have heq (x : X) : x ∈ B ↔ IsPostcriticalPoint f e x := by
      refine ⟨fun hx => ?_, hpost x⟩
      by_contra h
      have hxR : x ∈ R := mem_filter.2 ⟨hx, h⟩
      rw [Finset.card_eq_zero.1 hRzero] at hxR
      exact notMem_empty x hxR
    exact hex ⟨B, hB₄, heq, fun x hx => (hc x ((hC x).2 hx)).2, fun x hx => ((hb x).1 hx).2⟩
  refine ⟨m, hm, fun I hI hcard => ?_⟩
  have hnsub : ¬ I ⊆ B := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨a, ha, hna⟩ := Finset.not_subset.1 hnsub
  refine ⟨a, ha, ?_⟩
  have h : ¬ ∀ x, f^[m] x = a → UnramifiedAlong f e m x → x ∈ A :=
    fun h => hna (mem_markedWithoutExternalUnramifiedPreimage.2 ⟨hI ha, h⟩)
  push Not at h
  obtain ⟨x, hx, hu, hnot⟩ := h
  exact ⟨x, hnot, hx, hu⟩

end Thurston
