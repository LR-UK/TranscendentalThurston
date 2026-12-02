module

public import Thurston.Obstruction.GeometricMatrixPow
public import Thurston.Obstruction.DescendantDisjointness

@[expose] public section

/-! # An arbitrary stable multicurve represents all its essential intermediate lifts -/

open Set Function SurfaceDynamics LiZhongQC

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- An essential nonperipheral last lift forces the intermediate core to be
essential and nonperipheral. -/
theorem essential_nonperipheral_of_essential_upperLift
    (hrel : PreservesInessentialOrPeripheralLifts hA)
    {n : ℕ} {β : C(Circle, puncturedOpens A)} (L : ClosedCircleLift (p n) β)
    (K : ClosedCircleLift (p 1) ((incl n).comp L.loop))
    (he : IsEssentialLoop ((incl 1).comp K.loop))
    (hp : ¬ IsPeripheralLoop A ((incl 1).comp K.loop)) :
    IsEssentialLoop ((incl n).comp L.loop) ∧ ¬ IsPeripheralLoop A ((incl n).comp L.loop) := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact (hrel 1 K (Or.inl h)).elim (fun h => h he) hp
  · intro h
    exact (hrel 1 K (Or.inr h)).elim (fun h => h he) hp

/-- Stability at depth one extends to every positive depth, by factoring the
actual regular iterate and transporting the last lift between representatives. -/
theorem IsStableCurveFamily.represents_positive_closedLift {ι : Type*} {c : ι → CurveRep A}
    (hstable : IsStableCurveFamily hA c) (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S)) (hrel : PreservesInessentialOrPeripheralLifts hA)
    (k : ℕ) (hk : 0 < k) (j : ι) (L : ClosedCircleLiftImage (p k) (c j).loop)
    (he : IsEssentialLoop ((incl k).comp L.choose.loop))
    (hp : ¬ IsPeripheralLoop A ((incl k).comp L.choose.loop)) :
    ∃ i, UnorientedHomotopic ((incl k).comp L.choose.loop) (c i).loop := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n with
  | zero => exact hstable.2.2 j L.choose he hp
  | succ n ih =>
    revert L
    rw [show (n + 1).succ = 1 + (n + 1) by omega]
    intro L he hp
    obtain ⟨E, hE⟩ := exists_equiv_joinRegularImages hA 1 (n + 1)
      A.finite_toSet hf hsing (c j).simple
    let w := E.symm L
    have hL : E w = L := E.apply_symm_apply _
    have hcomp := (hE w).2
    rw [hL] at hcomp
    have hK : UnorientedHomotopic ((incl 1).comp w.2.choose.loop) ((incl (1 + (n + 1))).comp L.choose.loop) :=
      Or.inl hcomp
    have he' := hK.essential_iff.2 he
    have hp' : ¬ IsPeripheralLoop A ((incl 1).comp w.2.choose.loop) :=
      fun h => hp (hK.peripheral_iff.1 h)
    obtain ⟨he₀, hp₀⟩ := essential_nonperipheral_of_essential_upperLift hA hrel w.1.choose w.2.choose he' hp'
    obtain ⟨a, ha⟩ := ih w.1 he₀ hp₀
    have hi : Injective ((incl (n + 1)).comp w.1.choose.loop) :=
      (inclusion_injective (f.regularIterateDomain_subset_compl hA _)).comp w.1.choose.simple
    obtain ⟨E', hE'⟩ := ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic
      (f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA 1) hi (c a).simple ha
    have hcong := ((hE' w.2).2.comp_target (incl 1))
    have hlast := hstable.2.2 a (E' w.2).choose (hcong.essential_iff.1 he')
      (fun h => hp' (hcong.peripheral_iff.2 h))
    obtain ⟨i, hi⟩ := hlast
    exact ⟨i, hK.symm.trans (hcong.trans hi)⟩

/-- The actual matrix powers for an arbitrary stable multicurve have all the
required intermediate lift representatives. -/
theorem IsStableCurveFamily.representsIntermediateLifts {ι : Type*} {c : ι → CurveRep A}
    (hstable : IsStableCurveFamily hA c) (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S)) (hrel : PreservesInessentialOrPeripheralLifts hA) :
    RepresentsIntermediateLifts hA c := by
  intro n hn i j L K hK
  obtain ⟨he, hp⟩ := essential_nonperipheral_of_essential_upperLift hA hrel L.choose K.choose
    (hK.essential_iff.2 (c i).essential) (fun h => (c i).nonperipheral (hK.peripheral_iff.1 h))
  exact hstable.represents_positive_closedLift hA hf hsing hrel n hn j L he hp

end Thurston
