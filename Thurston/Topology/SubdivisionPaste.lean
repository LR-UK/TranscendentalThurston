module

public import Thurston.Topology.IntervalOpenCover
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-! # Pasting on adjacent closed intervals -/

open Set Filter Topology

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Different pieces of a strictly increasing subdivision can overlap
only at an endpoint of each piece. -/
theorem subdivision_eq_endpoint_of_mem_two
    {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : StrictMono τ)
    {i j : Fin n} (hij : i < j) {x : ℝ}
    (hi : x ∈ Icc (τ i.castSucc) (τ i.succ))
    (hj : x ∈ Icc (τ j.castSucc) (τ j.succ)) :
    x = τ i.succ ∧ x = τ j.castSucc := by
  have h : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  have h' := hτ.monotone h
  exact ⟨le_antisymm hi.2 (h'.trans hj.1), le_antisymm (hi.2.trans h') hj.1⟩

/-- Compatible continuous pieces on a finite subdivision paste to a
continuous map, with an additional topological parameter. -/
theorem exists_continuousOn_subdivision_paste
    {n : ℕ} (hn : 0 < n) (τ : Fin (n + 1) → ℝ) (hτ : StrictMono τ)
    (V : Set X) (p : Fin n → X × ℝ → Y)
    (hcont : ∀ i, ContinuousOn (p i) (V ×ˢ Icc (τ i.castSucc) (τ i.succ)))
    (hmatch : ∀ i j x s, x ∈ V → s ∈ Icc (τ i.castSucc) (τ i.succ) →
      s ∈ Icc (τ j.castSucc) (τ j.succ) → p i (x, s) = p j (x, s))
    (y₀ : Y) :
    ∃ f : X × ℝ → Y, ContinuousOn f (V ×ˢ Icc (τ 0) (τ (Fin.last n))) ∧
      ∀ i, EqOn f (p i) (V ×ˢ Icc (τ i.castSucc) (τ i.succ)) := by
  classical
  let W (i : Fin n) := (univ : Set X) ×ˢ Icc (τ i.castSucc) (τ i.succ)
  let f (z : X × ℝ) := if h : ∃ i : Fin n, z ∈ W i then p h.choose z else y₀
  have hEq (i : Fin n) : EqOn f (p i) (V ×ˢ Icc (τ i.castSucc) (τ i.succ)) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have h : ∃ j : Fin n, (x, s) ∈ W j := ⟨i, mem_univ _, hs⟩
    change (if h : ∃ j : Fin n, (x, s) ∈ W j then p h.choose (x, s) else y₀) = p i (x, s)
    rw [dif_pos h]
    exact hmatch h.choose i x s hx h.choose_spec.2 hs
  refine ⟨f, ?_, hEq⟩
  let D := V ×ˢ Icc (τ 0) (τ (Fin.last n))
  let E (i : Fin n) : Set ↥D := (Subtype.val : ↥D → X × ℝ) ⁻¹' W i
  have hE (i : Fin n) : IsClosed (E i) :=
    (isClosed_univ.prod isClosed_Icc).preimage continuous_subtype_val
  have hCover : (⋃ i, E i) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨i, hi⟩ := exists_mem_subdivision_interval hn τ hτ.monotone z.property.2
    exact mem_iUnion.2 ⟨i, mem_univ _, hi⟩
  rw [continuousOn_iff_continuous_restrict]
  apply (locallyFinite_of_finite E).continuous hCover hE
  intro i
  refine ((hcont i).comp continuous_subtype_val.continuousOn ?_).congr ?_
  · exact fun z hz => ⟨z.property.1, hz.2⟩
  · exact fun z hz => hEq i ⟨z.property.1, hz.2⟩

end Thurston