module

public import Thurston.PartialMap.IterateFactor
public import Thurston.PartialMap.ClosedLiftImageFactor
public import Thurston.PartialMap.LiftIntersection

@[expose] public section

/-! # Comparing the intersection of lifts at unequal depths -/

open Set Function SurfaceDynamics

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Set S}

/-- Include the domain of a regular iterate in the originally punctured surface. -/
def regularDomainInclusion
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (k : ℕ) :
    C(f.regularIterateDomain A k, (Aᶜ : Set S)) :=
  ⟨inclusion (f.regularIterateDomain_subset_compl hA k), continuous_inclusion _⟩

/-- Compare a depth-`m` lift with a depth-`m+n` lift by comparing the first
target with a depth-`n` intermediate lift of the second target. The hypothesis
on intermediate lifts is used only for one admitting the specified upper lift. -/
theorem loopInt_eq_zero_of_intermediate_lifts (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ)
    {α β : C(Circle, (Aᶜ : Set S))} (hβ : Injective β)
    (L : ClosedCircleLift (f.regularIterateMap A m) α)
    (K : ClosedCircleLift (f.regularIterateMap A (m + n)) β)
    (hcross : ∀ M : ClosedCircleLift (f.regularIterateMap A n) β,
      ∀ N : ClosedCircleLift (f.regularIterateStep A m n) M.loop, N.loop = K.loop →
        loopInt α ((regularDomainInclusion hA n).comp M.loop) = 0) :
    loopInt ((regularDomainInclusion hA m).comp L.loop)
      ((regularDomainInclusion hA (m + n)).comp K.loop) = 0 := by
  let p := f.regularIterateStep A m n
  let q := f.regularIterateMap A n
  have hp : IsCoveringMap p := f.isCoveringMap_regularIterateStep hAfin hf hsing hA m n
  have hq : IsCoveringMap q := f.isCoveringMap_regularIterateMap hAfin hf hsing hA n
  have hfac : f.regularIterateMap A (m + n) = q ∘ p := f.regularIterateMap_add A m n
  have hc : IsCoveringMap (q ∘ p) := hfac ▸ f.isCoveringMap_regularIterateMap hAfin hf hsing hA (m + n)
  let K' : ClosedCircleLift (q ∘ p) β :=
    ⟨K.loop, K.simple, K.degree, K.degree_pos,
      fun z => (congrFun hfac (K.loop z)).symm.trans (K.projection z)⟩
  obtain ⟨M, N, hN, -⟩ := K'.exists_factor hp hq hc hβ
  let J : C(f.regularIterateDomain A (m + n), f.regularIterateDomain A m) :=
    ⟨inclusion (f.regularIterateDomain_add_subset hA m n), continuous_inclusion _⟩
  let Kₘ := J.comp N.loop
  have hcproj : f.regularIterateMap A m ∘ Kₘ =
      ((regularDomainInclusion hA n).comp M.loop) ∘ circlePower (N.degree : ℤ) := by
    funext z
    have he := congrFun (f.regularIterateStep_comp_inclusion hA m n) (N.loop z)
    change regularDomainInclusion hA n (p (N.loop z)) =
      f.regularIterateMap A m (Kₘ z) at he
    exact he.symm.trans (congrArg (regularDomainInclusion hA n) (N.projection z))
  have hInt := loopInt_eq_zero_of_lifts (f.isCoveringMap_regularIterateMap hAfin hf hsing hA m)
    (regularDomainInclusion hA m)
    (inclusion_injective (f.regularIterateDomain_subset_compl hA m)) (circlePower (L.degree : ℤ))
    (circlePower (N.degree : ℤ)) (funext L.projection) hcproj (hcross M N hN)
  have heq : (regularDomainInclusion hA m).comp Kₘ =
      (regularDomainInclusion hA (m + n)).comp K.loop := by
    ext z
    change (regularDomainInclusion hA m (J (N.loop z)) : S) =
      (regularDomainInclusion hA (m + n) (K.loop z) : S)
    rw [show N.loop = K.loop from hN]
    rfl
  rwa [heq] at hInt

end Thurston

