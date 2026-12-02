module

public import Thurston.Obstruction.LevyDescendants

@[expose] public section

/-! # From disjointness with the base cap to pairwise disjointness of the cap chain -/

open Set Function SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- An actual chain of one-step lifts gives the specified geometric lift
between any two of its levels, with the original marks retained. -/
theorem nonempty_geometricLiftsInClass_of_marked_cap_chain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (β : ℕ → CurveRep A) {N : ℕ}
    (hlift : ∀ j < N, Nonempty (GeometricLiftsInClass hA 1 (β (j + 1)) (β j)))
    (a k : ℕ) (hk : 0 < k) (hN : a + k ≤ N) :
    Nonempty (GeometricLiftsInClass hA k (β (a + k)) (β a)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero => exact hlift a (by omega)
  | succ k ih =>
    obtain ⟨U⟩ := ih (by omega)
    obtain ⟨L⟩ := hlift (a + (k + 1)) (by omega)
    have h := nonempty_geometricLiftsInClass_add hA hf hsing L U
    rw [Nat.add_comm 1 (k + 1)] at h
    simpa only [Nat.add_assoc] using h

/-- Once every cap has zero intersection with the base cap on the common
flat surface, simultaneous pullback gives zero intersection for every
pair of caps. The zero self-intersections are included. -/
theorem loopInt_eq_zero_of_marked_cap_chain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (β : ℕ → CurveRep A) {N : ℕ}
    (hlift : ∀ j < N, Nonempty (GeometricLiftsInClass hA 1 (β (j + 1)) (β j)))
    (hbase : ∀ j ≤ N, loopInt (β j).loop (β 0).loop = 0) :
    ∀ i ≤ N, ∀ j ≤ N, loopInt (β i).loop (β j).loop = 0 := by
  have hordered (i j : ℕ) (hij : j ≤ i) (hi : i ≤ N) :
      loopInt (β i).loop (β j).loop = 0 := by
    by_cases hj : j = 0
    · subst j
      exact hbase i hi
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨L⟩ := nonempty_geometricLiftsInClass_of_marked_cap_chain hA hf hsing β hlift
      a j hjpos (by omega)
    obtain ⟨C⟩ := nonempty_geometricLiftsInClass_of_marked_cap_chain hA hf hsing β hlift
      0 j hjpos (by omega)
    have hfirst : UnorientedHomotopic
        ((regularDomainInclusion hA j).comp L.1.choose.loop) (β (j + a)).loop := by
      rw [Nat.add_comm j a]
      exact L.2
    have hsecond : UnorientedHomotopic
        ((regularDomainInclusion hA j).comp C.1.choose.loop) (β j).loop := by
      simpa only [Nat.zero_add] using C.2
    refine (loopInt_congr hfirst hsecond).symm.trans ?_
    exact loopInt_eq_zero_of_lifts
      (f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA j)
      (regularDomainInclusion hA j) (inclusion_injective (f.regularIterateDomain_subset_compl hA j))
      (circlePower (L.1.choose.degree : ℤ)) (circlePower (C.1.choose.degree : ℤ))
      (funext L.1.choose.projection) (funext C.1.choose.projection) (hbase a (by omega))
  intro i hi j hj
  rcases le_total j i with hij | hij
  · exact hordered i j hij hi
  · rw [loopInt_comm]
    exact hordered j i hij hj

end Thurston
