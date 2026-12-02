module

public import Thurston.Obstruction.CylinderDescendants
public import Thurston.Topology.MarkedLoopClass

@[expose] public section

/-! # Descendant disjointness, comparing lifts at their actual depths -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- Inessential or peripheral classes only lift to inessential or peripheral
classes, in the original punctured marking. -/
def PreservesInessentialOrPeripheralLifts : Prop :=
  ∀ k {β : C(Circle, puncturedOpens A)} (L : ClosedCircleLift (p k) β),
    (¬ IsEssentialLoop β ∨ IsPeripheralLoop A β) →
    (¬ IsEssentialLoop ((incl k).comp L.loop) ∨
      IsPeripheralLoop A ((incl k).comp L.loop))

/-- Every essential final lift has an essential nonperipheral intermediate
class. A parallel representative may be used when the intermediate and base
classes agree. -/
theorem loopInt_eq_zero_of_descendants_at_ordered_depths {τ : Type*}
    (b : τ → CurveRep A) (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hrel : PreservesInessentialOrPeripheralLifts hA)
    (hbase : ∀ j α, IsCylinderDescendant hA b α → loopInt (b j).loop α.loop = 0)
    (m n : ℕ) (a c : τ) {α β : CurveRep A}
    (L : GeometricLiftsInClass hA m α (b a))
    (K : GeometricLiftsInClass hA (m + n) β (b c)) :
    loopInt α.loop β.loop = 0 := by
  refine (loopInt_congr L.2 K.2).symm.trans ?_
  apply loopInt_eq_zero_of_intermediate_lifts A.finite_toSet hf hsing hA m n
    (b c).simple L.1.choose K.1.choose
  intro M N hN
  let J := N.includeRegularStep hA m n
  have hJ : (incl m).comp J.loop = (incl (m + n)).comp K.1.choose.loop := by
    ext z
    change (regularShortInclusion hA m n (N.loop z) : S) = (K.1.choose.loop z : S)
    rw [hN]
    rfl
  have hfinal : UnorientedHomotopic ((incl m).comp J.loop) β.loop := hJ.symm ▸ K.2
  have he : IsEssentialLoop ((incl n).comp M.loop) := by
    by_contra he
    rcases hrel m J (Or.inl he) with h | h
    · exact h (hfinal.essential_iff.2 β.essential)
    · exact β.nonperipheral (hfinal.peripheral_iff.1 h)
  have hn : ¬ IsPeripheralLoop A ((incl n).comp M.loop) := by
    intro hn
    rcases hrel m J (Or.inr hn) with h | h
    · exact h (hfinal.essential_iff.2 β.essential)
    · exact β.nonperipheral (hfinal.peripheral_iff.1 h)
  let γ : CurveRep A := ⟨(incl n).comp M.loop,
    (inclusion_injective (f.regularIterateDomain_subset_compl hA n)).comp M.simple, he, hn⟩
  have hcov := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA n
  have hdesc : IsCylinderDescendant hA b γ :=
    Or.inr ⟨n, c, M.exists_geometricLiftsInClass hA hcov (UnorientedHomotopic.refl γ.loop)⟩
  exact hbase a γ hdesc

/-- Disjointness from the original cores propagates to all depths of the stable family. -/
theorem cylinderDescendantClasses_pairwiseDisjoint_of_base {τ : Type*}
    (b : τ → CurveRep A) (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hrel : PreservesInessentialOrPeripheralLifts hA)
    (hbase : ∀ j α, IsCylinderDescendant hA b α → loopInt (b j).loop α.loop = 0) :
    (cylinderDescendantClasses hA b).Pairwise (fun α β => α.int β = 0) := by
  intro x hx y hy _
  obtain ⟨α, rfl, hα⟩ := hx
  obtain ⟨β, rfl, hβ⟩ := hy
  change loopInt α.loop β.loop = 0
  rcases hα with ⟨a, ha⟩ | ⟨m, a, ⟨L⟩⟩
  · rw [loopInt_congr ha (UnorientedHomotopic.refl β.loop)]
    exact hbase a β hβ
  rcases hβ with ⟨c, hc⟩ | ⟨n, c, ⟨K⟩⟩
  · rw [loopInt_comm, loopInt_congr hc (UnorientedHomotopic.refl α.loop)]
    exact hbase c α (Or.inr ⟨m, a, ⟨L⟩⟩)
  rcases le_total m n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact loopInt_eq_zero_of_descendants_at_ordered_depths hA b hf hsing hrel hbase m d a c L K
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [loopInt_comm]
    exact loopInt_eq_zero_of_descendants_at_ordered_depths hA b hf hsing hrel hbase n d c a K L

end Thurston
