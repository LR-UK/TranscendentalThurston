module

public import Thurston.Obstruction.StableDescendantFamily

@[expose] public section

/-! # Closed descendants of a Levy cycle at a common lifting depth -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- The two chosen lifts can be concatenated after matching their intermediate
marked class. The new class is the upper marked class. -/
theorem nonempty_geometricLiftsInClass_add
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    {m n : ℕ} {α β γ : CurveRep A} (L : GeometricLiftsInClass hA m α β)
    (C : GeometricLiftsInClass hA n β γ) :
    Nonempty (GeometricLiftsInClass hA (m + n) α γ) := by
  have hci : Injective ((incl n).comp C.1.choose.loop) :=
    (inclusion_injective (f.regularIterateDomain_subset_compl hA n)).comp C.1.choose.simple
  obtain ⟨E, hE⟩ := ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic
    (f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA m)
    β.simple hci C.2.symm
  obtain ⟨P, hP⟩ := exists_equiv_joinRegularImages hA m n A.finite_toSet hf hsing γ.simple
  let q := (⟨C.1, E L.1⟩ : Σ C : ClosedCircleLiftImage (p n) γ.loop,
    ClosedCircleLiftImage (p m) ((incl n).comp C.choose.loop))
  exact ⟨⟨P q, UnorientedHomotopic.trans (Or.inl (hP q).2.symm)
    (((hE L.1).2.comp_target (incl m)).symm.trans L.2)⟩⟩

/-- A Levy family consists of mutually zero-intersection classes with a chosen
degree-one lift from the next member to each member. A cycle gives these data. -/
def IsLevyFamily {ι : Type*} (b : ι → CurveRep A) (next : ι → ι) : Prop :=
  (∀ i j, loopInt (b i).loop (b j).loop = 0) ∧
    ∀ i, ∃ L : GeometricLiftsInClass hA 1 (b i) (b (next i)), L.1.choose.degree = 1

/-- Every member of a Levy family can be represented as a lift at any positive
depth of another member. -/
theorem IsLevyFamily.exists_geometricLift_at_positive_depth {ι : Type*}
    {b : ι → CurveRep A} {next : ι → ι} (hLevy : IsLevyFamily hA b next)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (n : ℕ) (hn : 0 < n) (i : ι) :
    ∃ j, Nonempty (GeometricLiftsInClass hA n (b i) (b j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction n generalizing i with
  | zero =>
    obtain ⟨L, -⟩ := hLevy.2 i
    exact ⟨next i, ⟨L⟩⟩
  | succ n ih =>
    obtain ⟨L, -⟩ := hLevy.2 i
    obtain ⟨j, ⟨C⟩⟩ := ih (next i)
    have h := nonempty_geometricLiftsInClass_add hA hf hsing L C
    rw [Nat.add_comm 1 (n + 1)] at h
    exact ⟨j, h⟩

/-- Once a descendant has one lifting depth, the degree-one arrows allow its
depth to be increased to any strictly larger depth. The base classes themselves
likewise have lifts at every positive depth. -/
theorem IsLevyFamily.exists_geometricLift_at_common_depth {ι : Type*}
    {b : ι → CurveRep A} {next : ι → ι} (hLevy : IsLevyFamily hA b next)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    {α : CurveRep A} (hα : IsCylinderDescendant hA b α) :
    ∃ m, ∀ n > m, ∃ j, Nonempty (GeometricLiftsInClass hA n α (b j)) := by
  rcases hα with ⟨i, hi⟩ | ⟨m, i, ⟨L⟩⟩
  · refine ⟨0, fun n hn => ?_⟩
    obtain ⟨j, ⟨C⟩⟩ := hLevy.exists_geometricLift_at_positive_depth hA hf hsing n hn i
    exact ⟨j, ⟨⟨C.1, C.2.trans hi.symm⟩⟩⟩
  · refine ⟨m, fun n hn => ?_⟩
    obtain ⟨j, ⟨C⟩⟩ := hLevy.exists_geometricLift_at_positive_depth hA hf hsing
      (n - m) (Nat.sub_pos_of_lt hn) i
    exact ⟨j, Nat.add_sub_of_le hn.le ▸ nonempty_geometricLiftsInClass_add hA hf hsing L C⟩

/-- All essential nonperipheral descendants of a Levy family have pairwise
zero intersection, by lifting disjoint representatives from a common depth. -/
theorem IsLevyFamily.descendantClasses_pairwiseDisjoint {ι : Type*}
    {b : ι → CurveRep A} {next : ι → ι} (hLevy : IsLevyFamily hA b next)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S)) :
    (cylinderDescendantClasses hA b).Pairwise (fun α β => α.int β = 0) := by
  intro x hx y hy _
  obtain ⟨α, rfl, hα⟩ := hx
  obtain ⟨β, rfl, hβ⟩ := hy
  obtain ⟨m, hm⟩ := hLevy.exists_geometricLift_at_common_depth hA hf hsing hα
  obtain ⟨n, hn⟩ := hLevy.exists_geometricLift_at_common_depth hA hf hsing hβ
  let k := m + n + 1
  obtain ⟨i, ⟨L⟩⟩ := hm k (by dsimp [k]; omega)
  obtain ⟨j, ⟨C⟩⟩ := hn k (by dsimp [k]; omega)
  change loopInt α.loop β.loop = 0
  refine (loopInt_congr L.2 C.2).symm.trans ?_
  exact loopInt_eq_zero_of_lifts
    (f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k)
    (incl k) (inclusion_injective (f.regularIterateDomain_subset_compl hA k))
    (circlePower (L.1.choose.degree : ℤ)) (circlePower (C.1.choose.degree : ℤ))
    (funext L.1.choose.projection) (funext C.1.choose.projection) (hLevy.1 i j)

end Thurston
