module

public import Thurston.Levy.MarkedRegularTowerCoherence
public import Thurston.PartialMap.DescendantIntersection
public import Thurston.Levy.PuncturedCapCircle

@[expose] public section

/-! # The actual adjacent cap powers in the original marking -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Read an actual point of the marked regular tower in its original
punctured surface. -/
def markedRegularOpenToOriginal
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ) :
    C(puncturedCompositeOpen (A := A) hf M j, puncturedOpens A) :=
  (regularDomainInclusion hA j).comp (markedPuncturedRegularIterateEquiv hf hA M j).symm

/-- The deeper regular domain lies in the original one-step domain. -/
def markedRegularOpenToOriginalStep
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ) :
    C(puncturedCompositeOpen (A := A) hf M (j + 1), f.regularIterateDomain (A : Set S) 1) :=
  let hsub : f.regularIterateDomain (A : Set S) (j + 1) ⊆ f.regularIterateDomain (A : Set S) 1 := by
    rw [Nat.add_comm]
    exact f.regularIterateDomain_add_subset hA 1 j
  (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(_, _)).comp (markedPuncturedRegularIterateEquiv hf hA M (j + 1)).symm

/-- The one-step map and inclusion on the original domain read the
same actual points and images as the marked adjacent levels. -/
theorem markedRegularOpenToOriginalStep_eq
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ) :
    let K := markedRegularOpenToOriginalStep hf hA M j
    (regularDomainInclusion hA 1).comp K = markedRegularOpenToOriginal hf hA M (j + 1) ∧
    f.regularIterateMap (A : Set S) 1 ∘ K =
      markedRegularOpenToOriginal hf hA M j ∘ markedPuncturedIterateBetween hf hs hA M (Nat.le_succ j) := by
  intro K
  refine ⟨rfl, ?_⟩
  funext y
  apply Subtype.ext
  let e := markedPuncturedRegularIterateEquiv hf hA M j
  let z := (markedPuncturedRegularIterateEquiv hf hA M (j + 1)).symm y
  change f.totalize^[1] (z : S) =
    (e.symm (e (f.regularIterateBetween (A : Set S) (Nat.le_succ j) z)) : S)
  rw [e.symm_apply_apply, LocalMap.regularIterateBetween_val, show j.succ - j = 1 by omega]

/-- A power relation between actual marked circles is the claimed
closed circle lift of the same degree for the original map. -/
theorem exists_original_closedCircleLift_of_marked_adjacent_power
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ)
    (α : C(Circle, puncturedCompositeOpen (A := A) hf M j))
    (β : C(Circle, puncturedCompositeOpen (A := A) hf M (j + 1))) (hβ : Injective β)
    {d : ℕ} (hd : 0 < d)
    (hPow : ∀ z, markedPuncturedIterateBetween hf hs hA M (Nat.le_succ j) (β z) =
      α (circlePower (d : ℤ) z)) :
    ∃ L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1)
        ((markedRegularOpenToOriginal hf hA M j).comp α),
      (regularDomainInclusion hA 1).comp L.loop = (markedRegularOpenToOriginal hf hA M (j + 1)).comp β ∧
      L.degree = d := by
  let K := markedRegularOpenToOriginalStep hf hA M j
  have hsub : f.regularIterateDomain (A : Set S) (j + 1) ⊆ f.regularIterateDomain (A : Set S) 1 := by
    rw [Nat.add_comm]
    exact f.regularIterateDomain_add_subset hA 1 j
  have hi : Injective K := (inclusion_injective hsub).comp
    (markedPuncturedRegularIterateEquiv hf hA M (j + 1)).symm.injective
  obtain ⟨hIn, hStep⟩ := markedRegularOpenToOriginalStep_eq hf hs hA M j
  let γ := (markedRegularOpenToOriginal hf hA M j).comp α
  have hProj (z : Circle) : f.regularIterateMap (A : Set S) 1 ((K.comp β) z) =
      γ (circlePower (d : ℤ) z) :=
    (congrFun hStep (β z)).trans (congrArg (markedRegularOpenToOriginal hf hA M j) (hPow z))
  let L := ClosedCircleLift.of_cap_power (f.regularIterateMap (A : Set S) 1) γ (K.comp β)
    (hi.comp hβ) hd hProj
  exact ⟨L, (ContinuousMap.comp_assoc _ _ _).symm.trans (congrArg (fun J => J.comp β) hIn), rfl⟩

end Thurston
