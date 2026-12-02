module

public import Thurston.Levy.StableCoverCapSystem
public import Thurston.Levy.CoverTowerWithBase
public import Thurston.PartialMap.CircleLiftFactor

@[expose] public section

/-! # The cap power and order across a finite string of covering maps -/

open Set Function LiZhongQC Topology
open scoped Classical
noncomputable section
namespace Thurston

universe u

/-- A string of exact cap powers has a composite degree. The same degree
governs the composite map on the circle and the differential's order. -/
theorem exists_cap_power_and_order_of_steps
    {n : ℕ} {I Y : Fin (n + 1) → Type u}
    (α : ∀ j, I j → Circle → Y j) (ord : ∀ j, I j → ℤ)
    (parent : ∀ j : Fin n, I j.succ → I j.castSucc)
    (degree : ∀ j : Fin n, I j.succ → ℕ)
    (hd : ∀ j i, 0 < degree j i)
    (f : ∀ {i j : Fin (n + 1)}, i ≤ j → Y j → Y i)
    (hId : ∀ j x, f (i := j) (j := j) le_rfl x = x)
    (hComp : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) x,
      f (hij.trans hjk) x = f hij (f hjk x))
    (hPower : ∀ (j : Fin n) i z, f (Fin.castSucc_le_succ j) (α j.succ i z) =
      α j.castSucc (parent j i) (circlePower (degree j i : ℤ) z))
    (hOrder : ∀ (j : Fin n) i, ord j.succ i + 2 =
      (degree j i : ℤ) * (ord j.castSucc (parent j i) + 2))
    (i : Fin (n + 1)) (m : ℕ) (hm : (i : ℕ) + m < n + 1) :
    let j : Fin (n + 1) := ⟨(i : ℕ) + m, hm⟩
    let hij : i ≤ j := Nat.le_add_right _ _
    ∀ a : I j, ∃ b : I i, ∃ d : ℕ, 0 < d ∧
      (∀ z, f hij (α j a z) = α i b (circlePower (d : ℤ) z)) ∧
      ord j a + 2 = (d : ℤ) * (ord i b + 2) := by
  induction m with
  | zero =>
    intro j hij a
    change I i at a
    refine ⟨a, 1, Nat.one_pos, ?_, ?_⟩
    · intro z
      simpa [j, hij, circlePower] using hId i (α i a z)
    · change ord i a + 2 = ((1 : ℕ) : ℤ) * (ord i a + 2)
      simp
  | succ m ih =>
    intro j hij a
    let k : Fin n := ⟨(i : ℕ) + m, by omega⟩
    have hik : i ≤ k.castSucc := Nat.le_add_right _ _
    change I k.succ at a
    obtain ⟨b, d, hd', hα, hord⟩ := ih (by omega) (parent k a)
    change (∀ z, f hik (α k.castSucc (parent k a) z) = α i b (circlePower (d : ℤ) z)) at hα
    change ord k.castSucc (parent k a) + 2 = (d : ℤ) * (ord i b + 2) at hord
    refine ⟨b, d * degree k a, Nat.mul_pos hd' (hd k a), ?_, ?_⟩
    · intro z
      change f (hik.trans (Fin.castSucc_le_succ k)) (α k.succ a z) = _
      rw [hComp hik (Fin.castSucc_le_succ k), hPower k, hα]
      change α i b ((z ^ (degree k a : ℤ)) ^ (d : ℤ)) = α i b (z ^ ((d * degree k a : ℕ) : ℤ))
      rw [← zpow_mul, Nat.cast_mul]
      rw [mul_comm (degree k a : ℤ) (d : ℤ)]
    · change ord k.succ a + 2 = _
      rw [hOrder, hord, Nat.cast_mul]
      ring

/-- Compatibility of the placements with adjacent maps also gives
compatibility with the covering between any two levels. -/
theorem placed_core_compatibility_of_steps
    {n : ℕ} {X Y : Fin (n + 1) → Type u} (B : ∀ j, Set (X j))
    (P : ∀ j, B j → Y j)
    (p : ∀ {i j : Fin (n + 1)}, i ≤ j → X j → X i)
    (q : ∀ {i j : Fin (n + 1)}, i ≤ j → Y j → Y i)
    (hpId : ∀ j x, p (i := j) (j := j) le_rfl x = x)
    (hqId : ∀ j x, q (i := j) (j := j) le_rfl x = x)
    (hpComp : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) x,
      p (hij.trans hjk) x = p hij (p hjk x))
    (hqComp : ∀ {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) x,
      q (hij.trans hjk) x = q hij (q hjk x))
    (hStep : ∀ (j : Fin n) (x : B j.succ), ∃ hx : p (Fin.castSucc_le_succ j) x ∈ B j.castSucc,
      q (Fin.castSucc_le_succ j) (P j.succ x) = P j.castSucc ⟨p (Fin.castSucc_le_succ j) x, hx⟩)
    (i : Fin (n + 1)) (m : ℕ) (hm : (i : ℕ) + m < n + 1) :
    let j : Fin (n + 1) := ⟨(i : ℕ) + m, hm⟩
    let hij : i ≤ j := Nat.le_add_right _ _
    ∀ x : B j, ∃ hx : p hij x ∈ B i, q hij (P j x) = P i ⟨p hij x, hx⟩ := by
  induction m with
  | zero =>
    intro j hij x
    change B i at x
    change ∃ hx : p (i := i) (j := i) le_rfl x ∈ B i,
      q (i := i) (j := i) le_rfl (P i x) = P i ⟨p (i := i) (j := i) le_rfl x, hx⟩
    rw [hpId, hqId]
    exact ⟨x.2, rfl⟩
  | succ m ih =>
    intro j hij x
    let k : Fin n := ⟨(i : ℕ) + m, by omega⟩
    have hi : i ≤ k.castSucc := Nat.le_add_right _ _
    change B k.succ at x
    obtain ⟨hx, hqx⟩ := hStep k x
    obtain ⟨hy, hqy⟩ := ih (by omega) ⟨p (Fin.castSucc_le_succ k) x, hx⟩
    change p hi (p (Fin.castSucc_le_succ k) x) ∈ B i at hy
    change q hi (P k.castSucc ⟨p (Fin.castSucc_le_succ k) x, hx⟩) =
      P i ⟨p hi (p (Fin.castSucc_le_succ k) x), hy⟩ at hqy
    have hP := hpComp hi (Fin.castSucc_le_succ k) (x : X k.succ)
    have hQ := hqComp hi (Fin.castSucc_le_succ k) (P k.succ x)
    refine ⟨hP.symm ▸ hy, ?_⟩
    change q (hi.trans (Fin.castSucc_le_succ k)) (P k.succ x) = _
    rw [hQ, hqx, hqy]
    exact congrArg (P i) (Subtype.ext hP.symm)

namespace CoverTowerWithBase

/-- The identity map on each level is preserved when the raw base is
adjoined to the tower. -/
theorem between_self
    {I : Type*} [Preorder I] {X : ℕ → Type u} {Y : I → ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] [∀ i n, TopologicalSpace (Y i n)]
    (p : ∀ i n, C(Y i n, X n)) (P : ∀ n {i j : I}, i ≤ j → C(Y j n, Y i n))
    (hId : ∀ n i, P n (i := i) (j := i) le_rfl = ContinuousMap.id _)
    (n : ℕ) (i : WithBot I) :
    between p P n (i := i) (j := i) le_rfl = ContinuousMap.id _ := by
  cases i using WithBot.recBotCoe with
  | bot => rfl
  | coe i => exact hId n i

/-- The projection to a lower level commutes with composition after
adjoining the raw base. -/
theorem between_comp
    {I : Type*} [Preorder I] {X : ℕ → Type u} {Y : I → ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] [∀ i n, TopologicalSpace (Y i n)]
    (p : ∀ i n, C(Y i n, X n)) (P : ∀ n {i j : I}, i ≤ j → C(Y j n, Y i n))
    (hP : ∀ n {i j : I} (h : i ≤ j), (p i n).comp (P n h) = p j n)
    (hComp : ∀ n {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      (P n hij).comp (P n hjk) = P n (hij.trans hjk))
    (n : ℕ) {i j k : WithBot I} (hij : i ≤ j) (hjk : j ≤ k) :
    (between p P n hij).comp (between p P n hjk) = between p P n (hij.trans hjk) := by
  cases i using WithBot.recBotCoe with
  | bot => exact projection_comp_between p P hP n hjk
  | coe i =>
    cases j using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot i hij).elim
    | coe j =>
      cases k using WithBot.recBotCoe with
      | bot => exact (WithBot.not_coe_le_bot j hjk).elim
      | coe k => exact hComp n (WithBot.coe_le_coe.1 hij) (WithBot.coe_le_coe.1 hjk)

end CoverTowerWithBase

end Thurston
