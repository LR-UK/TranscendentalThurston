module

public import Thurston.Levy.EndAtlasTowerProjection

@[expose] public section

/-! # Cap powers and completeness over the common stable component -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- Compose the successive cap powers with the initial projection
to the stable component. Each cap over the stable component is found
by the corresponding completeness induction. -/
theorem exists_power_projection_of_end_tower_to_base
    {n : ℕ} {B : Type u} {X : Fin (n + 1) → Type u}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, ChartedSpace ℂ (X j)] [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : PuncturedEndAtlas B) (A : ∀ j, PuncturedEndAtlas (X j))
    (G : ∀ j, X j → B) (p : ∀ j : Fin n, X j.succ → X j.castSucc)
    (hG : ∀ j : Fin n, G j.castSucc ∘ p j = G j.succ)
    (ι₀ : (A 0).Index → D.Index) (e₀ : (A 0).Index → ℕ) (he₀ : ∀ i, 0 < e₀ i)
    (hG₀ : ∀ i z, G 0 ((A 0).cap i z) = D.cap (ι₀ i) (puncturedDiscPow (he₀ i).ne' z))
    (hC₀ : ∀ x, G 0 x ∈ ⋃ j, range (D.cap j) → ∃ i, x ∈ range ((A 0).cap i))
    (κ : ∀ j : Fin n, (A j.succ).Index → (A j.castSucc).Index)
    (d : ∀ j : Fin n, (A j.succ).Index → ℕ) (hd : ∀ j i, 0 < d j i)
    (hPow : ∀ (j : Fin n) i z, p j ((A j.succ).cap i z) =
      (A j.castSucc).cap (κ j i) (puncturedDiscPow (hd j i).ne' z))
    (hC : ∀ (j : Fin n) x, p j x ∈ ⋃ l, range ((A j.castSucc).cap l) →
      ∃ i, x ∈ range ((A j.succ).cap i)) :
    ∃ (ι : ∀ j, (A j).Index → D.Index) (e : ∀ j, (A j).Index → ℕ) (he : ∀ j i, 0 < e j i),
      (∀ i, ι 0 i = ι₀ i ∧ e 0 i = e₀ i) ∧
      (∀ (j : Fin n) i, ι j.succ i = ι j.castSucc (κ j i) ∧
        e j.succ i = d j i * e j.castSucc (κ j i)) ∧
      (∀ j i z, G j ((A j).cap i z) = D.cap (ι j i) (puncturedDiscPow (he j i).ne' z)) ∧
      ∀ j x, G j x ∈ ⋃ i, range (D.cap i) → ∃ i, x ∈ range ((A j).cap i) := by
  let ι : ∀ j, (A j).Index → D.Index := Fin.induction ι₀ (fun j a i => a (κ j i))
  let e : ∀ j, (A j).Index → ℕ := Fin.induction e₀ (fun j a i => d j i * a (κ j i))
  have he (j : Fin (n + 1)) (i : (A j).Index) : 0 < e j i := by
    induction j using Fin.induction with
    | zero => simpa only [e, Fin.induction_zero] using he₀ i
    | succ j h => simpa only [e, Fin.induction_succ] using Nat.mul_pos (hd j i) (h (κ j i))
  refine ⟨ι, e, he, fun i => ⟨by simp [ι], by simp [e]⟩, fun j i => ⟨by simp [ι], by simp [e]⟩, ?_, ?_⟩
  · apply Fin.induction
    · intro i z
      simpa only [ι, Fin.induction_zero, e] using hG₀ i z
    · intro j h i z
      rw [← congrFun (hG j) ((A j.succ).cap i z)]
      change G j.castSucc (p j ((A j.succ).cap i z)) = _
      rw [hPow j, h (κ j i)]
      have hι : ι j.succ i = ι j.castSucc (κ j i) := by simp [ι]
      have hE : e j.succ i = d j i * e j.castSucc (κ j i) := by simp [e]
      rw [hι]
      congr 1
      apply Subtype.ext
      rw [coe_puncturedDiscPow_apply, coe_puncturedDiscPow_apply, coe_puncturedDiscPow_apply, ← pow_mul, hE]
  · apply Fin.induction
    · exact hC₀
    · intro j h x hx
      have hEq : G j.castSucc (p j x) = G j.succ x := congrFun (hG j) x
      obtain ⟨i, hi⟩ := h (p j x) (hEq ▸ hx)
      exact hC j x (mem_iUnion.2 ⟨i, hi⟩)

end Thurston
