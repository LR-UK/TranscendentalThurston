module

public import Thurston.Obstruction.SphereUnramifiedPreimages
public import Thurston.Teichmuller.TotalIterateHyp
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-! # A uniform bound on inverse sheets in the finite-degree case -/

open Set Function TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A degree-`d` holomorphic sphere model in independent coordinates
bounds every fibre of the original map by `d`. -/
theorem finite_and_ncard_fibre_le_degree_of_sphere_model
    {S X : Type*} [TopologicalSpace S] {f : S → S}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (α β : S ≃ₜ X) (g : FiniteHolomorphicMap X X)
    (hModel : ∀ x, g (β x) = α (f x)) (y : S) :
    (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ degree g := by
  let E := f ⁻¹' {y}
  let V := g ⁻¹' {α y}
  have hMap : MapsTo β E V := by
    intro x hx
    change g (β x) = α y
    rw [hModel, show f x = y from hx]
  have hFin : E.Finite := (g.finite_fiber (α y)).of_injOn hMap β.injective.injOn
  refine ⟨hFin, (Set.ncard_le_ncard_of_injOn β hMap β.injective.injOn (g.finite_fiber (α y))).trans ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (g.finite_fiber (α y)), degree_eq_fiber_sum g (α y)]
  calc
    (g.finite_fiber (α y)).toFinset.card = ∑ _x ∈ (g.finite_fiber (α y)).toFinset, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ (g.finite_fiber (α y)).toFinset, localMultiplicity g x :=
      Finset.sum_le_sum fun x _ => localMultiplicity_pos g x

/-- A uniform one-step fibre bound multiplies along the iterates.
This yields the `d^k` bound for the number of inverse sheets. -/
theorem ncard_iterate_fibre_le_pow_of_fibre_bound
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : S → S} {d : ℕ} (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hBound : ∀ y, (f ⁻¹' {y}).ncard ≤ d) (k : ℕ) (y : S) :
    ((f^[k]) ⁻¹' {y}).ncard ≤ d ^ k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
      let B := (f^[k]) ⁻¹' {y}
      have hB : B.Finite := finite_preimage_iterate_of_finite_fibres hfin (finite_singleton y) k
      have hEq : (f^[k + 1]) ⁻¹' {y} = ⋃ z ∈ B, f ⁻¹' {z} := by
        rw [Function.iterate_succ, preimage_comp]
        ext x
        simp [B]
      have hSum : (∑ z ∈ hB.toFinset, (f ⁻¹' {z}).ncard) ≤ B.ncard * d := by
        calc
          _ ≤ ∑ _z ∈ hB.toFinset, d := Finset.sum_le_sum fun z _ => hBound z
          _ = B.ncard * d := by simp [Set.ncard_eq_toFinset_card B hB]
      rw [hEq, pow_succ]
      exact ((hB.ncard_biUnion_le fun z => f ⁻¹' {z}).trans
        (by simpa [← finsum_mem_eq_finite_toFinset_sum] using hSum)).trans (Nat.mul_le_mul_right d ih)

end Thurston