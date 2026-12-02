module

public import Thurston.Levy.RootedSphereClusters
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! # Individual marked points on a stable sphere component -/

open Set

namespace Thurston

/-- In a compatible family of sphere charts separating each triple of
labels, each marked point is a singleton on some limiting component. -/
theorem exists_singleton_sphere_mark
    {V J X : Type*} [Nonempty V] [Fintype J]
    (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k)
    (k : J) : ∃ v : V, ∀ j, u v j = u v k → j = k := by
  classical
  let B (v : V) := Finset.univ.filter fun j => u v j = u v k
  have hB (v : V) (j : J) : j ∈ B v ↔ u v j = u v k := by simp [B]
  have hex : ∃ n, ∃ v, (B v).card = n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨_, v, rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  have hmin (w : V) : (B v).card ≤ (B w).card := by
    rw [hv]
    exact Nat.find_min' hex ⟨w, rfl⟩
  refine ⟨v, fun j hj => ?_⟩
  by_contra hn
  obtain ⟨l, hl, -⟩ := hthree v (u v k) (u v k)
  have hkl : k ≠ l := fun h => hl (congrArg (u v) h.symm)
  have hjl : j ≠ l := fun h => hl ((congrArg (u v) h.symm).trans hj)
  obtain ⟨w, hkj, hkl', -⟩ := hfull k j l (Ne.symm hn) hkl hjl
  have hvw : v ≠ w := fun h => hkj (h ▸ hj.symm)
  have ha : a v w = u v k := by
    by_contra hne
    have hk : k ∈ (sphereAttachmentBlock u a v w)ᶜ :=
      fun hh => hne hh.symm
    have hj' : j ∈ (sphereAttachmentBlock u a v w)ᶜ :=
      fun hh => hne (hh.symm.trans hj)
    exact hkj ((hbranch v w hvw hk).trans (hbranch v w hvw hj').symm)
  have hl' : u w l = a w v := hbranch v w hvw
    (show l ∈ (sphereAttachmentBlock u a v w)ᶜ from fun h => hl (h.trans ha))
  have hSub : B w ⊆ B v := by
    intro i hi
    apply (hB v i).2
    by_contra hOut
    have hOut' : i ∈ (sphereAttachmentBlock u a v w)ᶜ := fun h => hOut (h.trans ha)
    have he : u w i = a w v := hbranch v w hvw hOut'
    exact hkl' (((hB w i).1 hi).symm.trans (he.trans hl'.symm))
  have hNe : B w ≠ B v := by
    intro he
    exact hkj ((hB w j).1 (he.symm ▸ (hB v j).2 hj)).symm
  exact (not_lt_of_ge (hmin w)) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSub, hNe⟩))


/-- A label which is alone at its limiting point cannot lie at an
attachment to another component. -/
theorem singleton_sphere_mark_ne_attachment
    {V J X : Type*} (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    {i j : V} (hij : i ≠ j) {k : J} (hs : ∀ l, u i l = u i k → l = k) :
    u i k ≠ a i j := by
  intro hAttach
  obtain ⟨l, hl, -⟩ := hthree j (a j i) (a j i)
  obtain ⟨m, hm, hml⟩ := hthree j (a j i) (u j l)
  have hL : u i l = a i j := hbranch j i hij.symm hl
  have hM : u i m = a i j := hbranch j i hij.symm hm
  have hlk := hs l (hL.trans hAttach.symm)
  have hmk := hs m (hM.trans hAttach.symm)
  exact hml (congrArg (u j) (hmk.trans hlk.symm))

/-- Each marked point is individually visible on exactly one component.
Every other component sees it in the direction of that component. -/
theorem existsUnique_singleton_sphere_mark
    {V J X : Type*} [Nonempty V] [Fintype J]
    (u : V → J → X) (a : V → V → X)
    (hbranch : ∀ i j, i ≠ j → (sphereAttachmentBlock u a i j)ᶜ ⊆ sphereAttachmentBlock u a j i)
    (hthree : ∀ (i : V) (x y : X), ∃ k : J, u i k ≠ x ∧ u i k ≠ y)
    (hfull : ∀ i j k : J, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, u v i ≠ u v j ∧ u v i ≠ u v k ∧ u v j ≠ u v k)
    (k : J) : ∃! v : V, ∀ j, u v j = u v k → j = k := by
  obtain ⟨v, hv⟩ := exists_singleton_sphere_mark u a hbranch hthree hfull k
  refine ⟨v, hv, fun w hw => ?_⟩
  by_contra h
  have h' : u v k ≠ a v w := singleton_sphere_mark_ne_attachment u a hbranch hthree (Ne.symm h) hv
  exact (singleton_sphere_mark_ne_attachment u a hbranch hthree h hw) (hbranch v w (Ne.symm h) h')

end Thurston
