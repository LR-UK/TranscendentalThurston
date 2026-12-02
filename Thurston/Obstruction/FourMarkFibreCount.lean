module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-! # The fibre count and equality case of the four-mark lemma -/

open Finset
namespace Thurston

/-- For a finite branched cover of the sphere, a finite set containing
all its own unramified preimages has at most four points. Equality
forces all critical points to be simple with values in the set, and
the unramified preimages are precisely the set itself. The total
ramification hypothesis is the sphere Riemann–Hurwitz identity. -/
theorem four_mark_ramification_count
    {X : Type*} (f : X → X) (e : X → ℕ) (B D C : Finset X) (d : ℕ) (hd : 2 ≤ d)
    (hpos : ∀ x, 1 ≤ e x) (hD : ∀ x, x ∈ D ↔ f x ∈ B)
    (hC : ∀ x, x ∈ C ↔ 1 < e x)
    (hcount : (∑ x ∈ D, e x) = d * B.card)
    (hRH : (∑ x ∈ C, (e x - 1)) = 2 * (d - 1))
    (hfixed : ∀ x, f x ∈ B → e x = 1 → x ∈ B) :
    B.card ≤ 4 ∧ (B.card = 4 →
      (∀ x ∈ C, f x ∈ B ∧ e x = 2) ∧ ∀ x, x ∈ B ↔ f x ∈ B ∧ e x = 1) := by
  classical
  let U := D.filter fun x => e x = 1
  let V := D.filter fun x => e x ≠ 1
  have hU : U ⊆ B := fun x hx =>
    hfixed x ((hD x).1 (mem_filter.1 hx).1) (mem_filter.1 hx).2
  have hV : V ⊆ C := fun x hx => (hC x).2 (lt_of_le_of_ne (hpos x) (mem_filter.1 hx).2.symm)
  have huv : (∑ x ∈ D, e x) = U.card + ∑ x ∈ V, e x := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun x => e x = 1)]
    have hu : (∑ x ∈ U, e x) = U.card := by
      calc
        _ = ∑ _x ∈ U, (1 : ℕ) := Finset.sum_congr rfl fun _ hx => (mem_filter.1 hx).2
        _ = _ := by simp
    exact congrArg (fun n => n + ∑ x ∈ V, e x) hu
  have hre (x : X) (hx : x ∈ V) : e x ≤ 2 * (e x - 1) := by
    have := (hC x).1 (hV hx)
    omega
  have hleV : (∑ x ∈ V, e x) ≤ ∑ x ∈ V, 2 * (e x - 1) :=
    Finset.sum_le_sum hre
  have hleC : (∑ x ∈ V, 2 * (e x - 1)) ≤ ∑ x ∈ C, 2 * (e x - 1) :=
    Finset.sum_le_sum_of_subset hV
  have hCsum : (∑ x ∈ C, 2 * (e x - 1)) = 4 * (d - 1) := by
    rw [← Finset.mul_sum, hRH]
    omega
  have huCard := Finset.card_le_card hU
  have htot : d * B.card ≤ B.card + 4 * (d - 1) := by omega
  have hsub : (d - 1) * B.card ≤ (d - 1) * 4 := by
    have hprod : d * B.card = (d - 1) * B.card + B.card := calc
      _ = ((d - 1) + 1) * B.card := congrArg (fun k => k * B.card) (by omega)
      _ = _ := by rw [Nat.add_mul, one_mul]
    rw [hprod] at htot
    omega
  refine ⟨Nat.le_of_mul_le_mul_left hsub (by omega), fun hfour => ?_⟩
  have hUeq : U = B := Finset.eq_of_subset_of_card_le hU (by
    rw [hfour] at hcount huCard
    omega)
  have hCV : (∑ x ∈ V, 2 * (e x - 1)) = ∑ x ∈ C, 2 * (e x - 1) := by
    rw [hfour] at hcount huCard
    omega
  have hVC : V = C := by
    apply Finset.eq_of_subset_of_card_le hV
    have hCsub : C ⊆ V := by
      intro x hx
      by_contra hn
      have hpos' : 0 < 2 * (e x - 1) := by have := (hC x).1 hx; omega
      have hsplit := Finset.add_sum_erase C (fun y => 2 * (e y - 1)) hx
      have hle : (∑ y ∈ V, 2 * (e y - 1)) ≤ ∑ y ∈ C.erase x, 2 * (e y - 1) :=
        Finset.sum_le_sum_of_subset fun y hy => mem_erase.2 ⟨fun h => hn (h ▸ hy), hV hy⟩
      omega
    exact Finset.card_le_card hCsub
  have hVeq : (∑ x ∈ V, e x) = ∑ x ∈ V, 2 * (e x - 1) := by
    rw [hfour] at hcount huCard
    omega
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · have hxV : x ∈ V := hVC.symm ▸ hx
    refine ⟨(hD x).1 (mem_filter.1 hxV).1, ?_⟩
    have hx' := (hC x).1 hx
    have hs₁ := Finset.add_sum_erase V e hxV
    have hs₂ := Finset.add_sum_erase V (fun y => 2 * (e y - 1)) hxV
    have hl : (∑ y ∈ V.erase x, e y) ≤ ∑ y ∈ V.erase x, 2 * (e y - 1) :=
      Finset.sum_le_sum fun y hy => hre y (mem_of_mem_erase hy)
    omega
  · have h : x ∈ U ↔ f x ∈ B ∧ e x = 1 := by simp only [U, mem_filter, hD]
    simpa only [hUeq] using h

end Thurston
