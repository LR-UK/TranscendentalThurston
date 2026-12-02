module

public import Thurston.Levy.ComplementaryDiscPoles
public import Thurston.Obstruction.UnramifiedPreimageSets

@[expose] public section

/-! # Four simple-pole cap discs force an essential boundary in finite degree -/

open Set Function Finset

namespace Thurston

/-- Suppose all complementary regions at the intermediate level are
disjoint discs with at most one mark. A simple-pole cap singles out a
mark in its disc. If every unramified pullback of that mark belongs to a
degree-one disc with a simple-pole cap, the four-mark lemma contradicts
the existence of four such cap discs. -/
theorem false_of_four_simple_pole_discs_and_every_unramified_pullback
    {S I : Type*} (f : S → S) (e : S → ℕ) (A : Finset S)
    (hforward : MapsTo f (A : Set S) (A : Set S)) {m : ℕ}
    (hfour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (P : Finset I) (hP : 4 ≤ P.card)
    (D : I → Set S) (V : I → Finset S) (ord ord' : S → ℤ)
    (hV : ∀ i ∈ P, (V i : Set S) ⊆ D i)
    (hD : ∀ i ∈ P, ∀ x ∈ D i, ∀ y ∈ D i, x ∈ A → y ∈ A → x = y)
    (hdisj : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (D i) (D j))
    (hmark : ∀ i ∈ P, ∀ x ∈ V i, ord x < 0 → x ∈ A)
    (hturn : ∀ i ∈ P, (1 : ℤ) = 2 + ∑ x ∈ V i, ord x)
    (hlift : ∀ i ∈ P, ∀ a ∈ D i, a ∈ A → ∀ x,
      f^[m] x = a → UnramifiedAlong f e m x →
      ∃ (D' : Set S) (V' : Finset S), x ∈ D' ∧ (V' : Set S) ⊆ D' ∧
        MapsTo (f^[m]) D' (D i) ∧ InjOn (f^[m]) D' ∧
        (∀ y ∈ V', ord' y < 0 → y ∈ A) ∧ (1 : ℤ) = 2 + ∑ y ∈ V', ord' y) :
    False := by
  classical
  obtain ⟨P₄, hP₄, hcard⟩ := Finset.exists_subset_card_eq hP
  have hmarks (i : P₄) : ∃ a ∈ D i, a ∈ A := by
    have hi := hP₄ i.2
    obtain ⟨a, haV, ha, -⟩ := exists_marked_pole_of_simple_cap_disc A (V i) ord
      (hmark i hi) (hturn i hi)
    exact ⟨a, hV i hi haV, ha⟩
  choose a haD haA using hmarks
  have hainj : Injective a := by
    intro i j h
    by_contra hne
    have hne' : (i : I) ≠ (j : I) := fun he => hne (Subtype.ext he)
    exact Set.disjoint_left.1 (hdisj i (hP₄ i.2) j (hP₄ j.2) hne') (haD i) (h.symm ▸ haD j)
  let B := (Finset.univ : Finset P₄).image a
  have hBA : B ⊆ A := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact haA i
  have hcardB : B.card = 4 := by
    rw [show B = (Finset.univ : Finset P₄).image a from rfl,
      Finset.card_image_of_injective _ hainj, Finset.card_univ, Fintype.card_coe, hcard]
  obtain ⟨b, hb, x, hxA, hxb, hxu⟩ := hfour B hBA hcardB
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨D', V', hxD, hV'D, hm, hi, hm', ht'⟩ :=
    hlift i (hP₄ i.2) (a i) (haD i) (haA i) x hxb hxu
  obtain ⟨y, hyV, hyA, -⟩ := exists_marked_pole_of_simple_cap_disc A V' ord' hm' ht'
  have hyD := hV'D hyV
  have hyfA := hforward.iterate m hyA
  have hyf : f^[m] y = a i :=
    hD i (hP₄ i.2) _ (hm hyD) _ (haD i) hyfA (haA i)
  exact hxA ((hi hxD hyD (hxb.trans hyf.symm)).symm ▸ hyA)

end Thurston
