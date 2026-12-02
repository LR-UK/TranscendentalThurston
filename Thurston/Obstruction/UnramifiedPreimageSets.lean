module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic

@[expose] public section

/-! # The stabilising preimage sets in the four-mark lemma -/

open Set Function
noncomputable section

namespace Thurston

/-- An iterate is unramified at a point when each step from that point
has local degree one. -/
def UnramifiedAlong {X : Type*} (f : X → X) (e : X → ℕ) : ℕ → X → Prop
  | 0, _ => True
  | n + 1, x => e x = 1 ∧ UnramifiedAlong f e n (f x)

theorem unramifiedAlong_succ_last {X : Type*} (f : X → X) (e : X → ℕ) (n : ℕ) (x : X) :
    UnramifiedAlong f e (n + 1) x ↔ UnramifiedAlong f e n x ∧ e (f^[n] x) = 1 := by
  induction n generalizing x with
  | zero => simp [UnramifiedAlong]
  | succ n ih =>
    change (e x = 1 ∧ UnramifiedAlong f e (n + 1) (f x)) ↔
      (e x = 1 ∧ UnramifiedAlong f e n (f x)) ∧ e (f^[n + 1] x) = 1
    rw [ih, iterate_succ_apply]
    exact and_assoc.symm

/-- The marked points whose unramified preimages at a given depth are
all marked. -/
def markedWithoutExternalUnramifiedPreimage {X : Type*}
    (A : Finset X) (f : X → X) (e : X → ℕ) (n : ℕ) : Finset X := by
  classical
  exact A.filter fun a => ∀ x, f^[n] x = a → UnramifiedAlong f e n x → x ∈ A

theorem mem_markedWithoutExternalUnramifiedPreimage {X : Type*}
    {A : Finset X} {f : X → X} {e : X → ℕ} {n : ℕ} {a : X} :
    a ∈ markedWithoutExternalUnramifiedPreimage A f e n ↔
      a ∈ A ∧ ∀ x, f^[n] x = a → UnramifiedAlong f e n x → x ∈ A := by
  classical
  simp [markedWithoutExternalUnramifiedPreimage]

/-- Surjectivity and the fact that every preimage of an unmarked point is
unmarked and unramified imply that the bad sets are decreasing. -/
theorem antitone_markedWithoutExternalUnramifiedPreimage {X : Type*}
    {A : Finset X} {f : X → X} {e : X → ℕ} (hf : Surjective f)
    (hA : ∀ x, f x ∉ A → x ∉ A ∧ e x = 1) :
    Antitone (markedWithoutExternalUnramifiedPreimage A f e) := by
  apply antitone_nat_of_succ_le
  intro n a ha
  obtain ⟨haA, h⟩ := mem_markedWithoutExternalUnramifiedPreimage.1 ha
  refine mem_markedWithoutExternalUnramifiedPreimage.2 ⟨haA, fun x hxa hux => ?_⟩
  by_contra hx
  obtain ⟨y, rfl⟩ := hf x
  have hy := hA y hx
  exact hy.1 (h y (by rwa [iterate_succ_apply]) ⟨hy.2, hux⟩)

/-- The decreasing bad sets of the four-mark lemma stabilise. Every
unramified preimage of a point of the final bad set is again in that set. -/
theorem exists_stable_unramified_preimage_set {X : Type*}
    {A : Finset X} {f : X → X} {e : X → ℕ} (hf : Surjective f)
    (hA : ∀ x, f x ∉ A → x ∉ A ∧ e x = 1) :
    ∃ m : ℕ, 0 < m ∧
      let B := markedWithoutExternalUnramifiedPreimage A f e m
      (∀ n ≥ m, markedWithoutExternalUnramifiedPreimage A f e n = B) ∧
      ∀ x, f x ∈ B → e x = 1 → x ∈ B := by
  classical
  let B := markedWithoutExternalUnramifiedPreimage A f e
  have hmono : Antitone B := antitone_markedWithoutExternalUnramifiedPreimage hf hA
  have hhas : ∃ c : ℕ, ∃ n : ℕ, (B n).card = c := ⟨(B 0).card, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hhas
  have hstable (n : ℕ) (hn : k ≤ n) : B n = B k :=
    Finset.eq_of_subset_of_card_le (hmono hn) (hk.symm ▸ Nat.find_min' hhas ⟨n, rfl⟩)
  let m := k + 1
  refine ⟨m, by omega, fun n hn => (hstable n (by omega)).trans (hstable m (by omega)).symm, ?_⟩
  intro x hx he
  have hn : B (m + 1) = B m := (hstable _ (by omega)).trans (hstable _ (by omega)).symm
  have hfx := (mem_markedWithoutExternalUnramifiedPreimage.1 (hn.symm ▸ hx : f x ∈ B (m + 1))).2
  have hxA : x ∈ A := by
    have hout {y : X} (j : ℕ) (hy : f^[j] y ∉ A) :
        y ∉ A ∧ UnramifiedAlong f e j y := by
      induction j generalizing y with
      | zero => exact ⟨hy, trivial⟩
      | succ j ih =>
        rw [iterate_succ_apply] at hy
        have h := ih hy
        exact ⟨(hA y h.1).1, (hA y h.1).2, h.2⟩
    by_contra hxA
    obtain ⟨y, hy⟩ := (hf.iterate m) x
    have h := hout m (hy.symm ▸ hxA)
    exact h.1 (hfx y (by rwa [iterate_succ_apply', hy])
      ((unramifiedAlong_succ_last f e m y).2 ⟨h.2, hy.symm ▸ he⟩))
  refine mem_markedWithoutExternalUnramifiedPreimage.2 ⟨hxA, fun y hy huy => ?_⟩
  exact hfx y (by rwa [iterate_succ_apply', hy])
    ((unramifiedAlong_succ_last f e m y).2 ⟨huy, hy.symm ▸ he⟩)

end Thurston
