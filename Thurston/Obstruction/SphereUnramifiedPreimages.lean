module

public import Thurston.Obstruction.FourMarkPreimages
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount

@[expose] public section

/-! # The four-mark unramified preimage lemma for holomorphic sphere maps -/

open Set Function Finset TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

namespace Thurston

/-- Above any finite set of values, the total multiplicity is the degree
times the number of values. -/
theorem exists_finset_preimage_with_total_multiplicity
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (B : Finset (OnePoint ℂ)) :
    ∃ D : Finset (OnePoint ℂ), (∀ x, x ∈ D ↔ f x ∈ B) ∧
      (∑ x ∈ D, localMultiplicity f x) = degree f * B.card := by
  classical
  have hD : (f ⁻¹' (B : Set (OnePoint ℂ))).Finite :=
    B.finite_toSet.preimage' fun y _ => f.finite_fiber y
  let D := hD.toFinset
  have hmem (x : OnePoint ℂ) : x ∈ D ↔ f x ∈ B := hD.mem_toFinset
  have hmap : ∀ x ∈ D, f x ∈ B := fun x hx => (hmem x).1 hx
  refine ⟨D, hmem, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (localMultiplicity f)]
  calc
    _ = ∑ _y ∈ B, degree f := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyD : D.filter (fun x => f x = y) = (f.finite_fiber y).toFinset := by
        ext x
        rw [Finset.mem_filter, hmem, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨And.right, fun h => ⟨h.symm ▸ hy, h⟩⟩
      rw [hyD, ← degree_eq_fiber_sum f y]
    _ = _ := by simp [mul_comm]

/-- For a nonexceptional finite holomorphic sphere map, the unramified
preimage lemma follows from the actual fibre-degree and
Riemann–Hurwitz theorems. -/
theorem exists_unramified_preimage_outside_marks_of_four_on_sphere
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (A : Finset (OnePoint ℂ))
    (hd : 2 ≤ degree f) (hforward : ∀ x ∈ A, f x ∈ A)
    (hbranch : f.branchValues ⊆ (A : Set (OnePoint ℂ)))
    (hex : ¬ HasOrbifoldSignature2222 f (localMultiplicity f)) :
    ∃ m : ℕ, 0 < m ∧ ∀ I : Finset (OnePoint ℂ), I ⊆ A → I.card = 4 →
      ∃ a ∈ I, ∃ x : OnePoint ℂ, x ∉ A ∧ f^[m] x = a ∧
        UnramifiedAlong f (localMultiplicity f) m x := by
  classical
  let C := f.finite_setOf_one_lt_localMultiplicity.toFinset
  have hC (x : OnePoint ℂ) : x ∈ C ↔ 1 < localMultiplicity f x :=
    Set.Finite.mem_toFinset _
  have hA (x : OnePoint ℂ) (hx : f x ∉ A) : x ∉ A ∧ localMultiplicity f x = 1 := by
    refine ⟨fun h => hx (hforward x h), ?_⟩
    apply Nat.le_antisymm _ (localMultiplicity_pos f x)
    exact Nat.le_of_not_gt (fun h => hx (hbranch ((f.mem_branchValues_iff (f x)).2 ⟨x, rfl, h⟩)))
  have hsupp : Function.support (fun x => localMultiplicity f x - 1) ⊆ (C : Set (OnePoint ℂ)) := by
    intro x hx
    exact (hC x).2 (Nat.lt_of_sub_ne_zero hx)
  have hRH := f.ramificationDegree_eq_two_mul_degree_sub_two
  rw [ramificationDegree_def, finsum_eq_sum_of_support_subset _ hsupp] at hRH
  have hcount : (∑ x ∈ C, (localMultiplicity f x - 1)) = 2 * (degree f - 1) := by
    omega
  exact exists_unramified_preimage_outside_marks_of_four f (localMultiplicity f) A C (degree f) hd
    f.surjective (localMultiplicity_pos f) hA hC (exists_finset_preimage_with_total_multiplicity f) hcount hex

/-- A sphere map of degree at least two has at least two branch values. -/
theorem two_le_ncard_branchValues_of_degree
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (hd : 2 ≤ degree f) :
    2 ≤ f.branchValues.ncard := by
  have hB := f.finite_branchValues
  have hT := hB.preimage' fun y _ => f.finite_fiber y
  have hle := Set.ncard_image_le (f := f) hT
  rw [Set.image_preimage_eq _ f.surjective] at hle
  have hc := f.ncard_preimage_branchValues_add_ramificationDegree
  have hr := f.ramificationDegree_eq_two_mul_degree_sub_two
  by_contra! h
  by_cases h₀ : f.branchValues.ncard = 0
  · rw [h₀, mul_zero] at hc
    omega
  · have h₁ : f.branchValues.ncard = 1 := by omega
    rw [h₁, mul_one] at hc
    omega

/-- Two forward-invariant marks containing the branch values of a sphere
map of degree at least two are also backward invariant. -/
theorem preimage_eq_of_two_marks_on_sphere
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) (A : Finset (OnePoint ℂ))
    (hcard : A.card = 2) (hforward : ∀ x ∈ A, f x ∈ A)
    (hbranch : f.branchValues ⊆ (A : Set (OnePoint ℂ))) :
    f ⁻¹' (A : Set (OnePoint ℂ)) = (A : Set (OnePoint ℂ)) := by
  have hT := A.finite_toSet.preimage' fun y _ => f.finite_fiber y
  have hc := f.ncard_preimage_add_ramificationDegree A.finite_toSet hbranch
  rw [Set.ncard_coe_finset, hcard, mul_comm (degree f) 2] at hc
  have hr := f.ramificationDegree_eq_two_mul_degree_sub_two
  symm
  apply Set.eq_of_subset_of_ncard_le (fun x hx => hforward x hx) _ hT
  rw [Set.ncard_coe_finset, hcard]
  omega

end Thurston
