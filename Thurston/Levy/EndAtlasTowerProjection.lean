module

public import Thurston.Levy.PuncturedEndTower

@[expose] public section

/-! # Projecting the cap charts through the whole finite tower -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
universe u

/-- Each cap projects to its original base cap with the product of
the degrees along the tower. -/
theorem exists_total_power_projection_of_end_atlas_tower
    {n : ℕ} {X : Fin (n + 1) → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : (j : Fin (n + 1)) → PuncturedEndAtlas (X j))
    (p : (j : Fin n) → X j.succ → X j.castSucc)
    (F : ∀ j, X j → X 0) (hF₀ : F 0 = id)
    (hF : ∀ j : Fin n, F j.castSucc ∘ p j = F j.succ)
    (κ : ∀ j : Fin n, (D j.succ).Index → (D j.castSucc).Index)
    (d : ∀ j : Fin n, (D j.succ).Index → ℕ)
    (hd : ∀ j i, 0 < d j i)
    (hPow : ∀ (j : Fin n) i z, p j ((D j.succ).cap i z) =
      (D j.castSucc).cap (κ j i) (puncturedDiscPow (hd j i).ne' z)) :
    ∃ (ι : ∀ j, (D j).Index → (D 0).Index)
      (e : ∀ j, (D j).Index → ℕ) (he : ∀ j i, 0 < e j i),
      (∀ i, ι 0 i = i ∧ e 0 i = 1) ∧
      (∀ (j : Fin n) i, ι j.succ i = ι j.castSucc (κ j i) ∧
        e j.succ i = d j i * e j.castSucc (κ j i)) ∧
      ∀ j i z, F j ((D j).cap i z) = (D 0).cap (ι j i) (puncturedDiscPow (he j i).ne' z) := by
  let ι : ∀ j, (D j).Index → (D 0).Index := Fin.induction id (fun j a i => a (κ j i))
  let e : ∀ j, (D j).Index → ℕ := Fin.induction (fun _ => 1) (fun j a i => d j i * a (κ j i))
  have hι₀ (i : (D 0).Index) : ι 0 i = i := by simp [ι]
  have he₀ (i : (D 0).Index) : e 0 i = 1 := by simp [e]
  have hιS (j : Fin n) (i : (D j.succ).Index) : ι j.succ i = ι j.castSucc (κ j i) := by simp [ι]
  have heS (j : Fin n) (i : (D j.succ).Index) : e j.succ i = d j i * e j.castSucc (κ j i) := by
    simp [e]
  have he : ∀ j i, 0 < e j i := by
    apply Fin.induction
    · intro i
      rw [he₀]
      exact Nat.one_pos
    · intro j h i
      rw [heS]
      exact Nat.mul_pos (hd j i) (h (κ j i))
  refine ⟨ι, e, he, fun i => ⟨hι₀ i, he₀ i⟩, fun j i => ⟨hιS j i, heS j i⟩, ?_⟩
  apply Fin.induction
  · intro i z
    rw [hF₀, id_eq, hι₀]
    congr 1
    apply Subtype.ext
    rw [coe_puncturedDiscPow_apply, he₀, pow_one]
  · intro j h i z
    have hP := congrFun (hF j) ((D j.succ).cap i z)
    change F j.castSucc (p j ((D j.succ).cap i z)) = _ at hP
    rw [hPow j i z, h (κ j i), ← hιS j i] at hP
    rw [← hP]
    congr 1
    apply Subtype.ext
    rw [coe_puncturedDiscPow_apply, coe_puncturedDiscPow_apply, coe_puncturedDiscPow_apply, heS, pow_mul]

end Thurston

