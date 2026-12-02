module

public import Thurston.Obstruction.GeometricMatrix
public import Thurston.Topology.MarkedCurveTransport
public import Thurston.Topology.MarkedLoopClass
public import Thurston.PartialMap.HomeomorphLiftImages

@[expose] public section

/-! # Left and right coordinate changes preserve the matrix of closed lifts -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Classical ENNReal
noncomputable section

namespace Thurston

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S] [T2Space T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T] {f : LocalMap S} {g : LocalMap T}
  {A : Finset S} {B : Finset T}

variable (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
  (hB : ∀ x : g.source, (x : T) ∈ B → g.map x ∈ B)

local notation "p" => f.regularIterateMap (A : Set S) 1
local notation "q" => g.regularIterateMap (B : Set T) 1
local notation "I" => (regularDomainInclusion hA 1 : C(f.regularIterateDomain (A : Set S) 1, puncturedOpens A))
local notation "J" => (regularDomainInclusion hB 1 : C(g.regularIterateDomain (B : Set T) 1, puncturedOpens B))

private theorem markedLiftImage_homotopic_of_leftRight_homeomorph
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (H : f.regularIterateDomain (A : Set S) 1 ≃ₜ g.regularIterateDomain (B : Set T) 1)
    (hproj : q ∘ H = puncturedHomeomorph α hα ∘ p)
    (hinc : (J).comp (H : C(f.regularIterateDomain (A : Set S) 1, g.regularIterateDomain (B : Set T) 1)) = (puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp I)
    (hcov : IsCoveringMap q) (b : CurveRep A) (L : ClosedCircleLiftImage p b.loop) :
    let E := ClosedCircleLiftImage.equivMapHomeomorph H (puncturedHomeomorph α hα) hproj
    ((puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp
      ((I).comp L.choose.loop)).Homotopic ((J).comp (E L).choose.loop) := by
  let U := puncturedHomeomorph α hα
  let Vc : C(puncturedOpens A, puncturedOpens B) := puncturedHomeomorph β hβ
  let E := ClosedCircleLiftImage.equivMapHomeomorph (β := b.loop) H U hproj
  have heq : (J).comp ((H : C(_, _)).comp L.choose.loop) = Vc.comp ((I).comp L.choose.loop) := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (fun e => e (L.choose.loop z)) hinc
  have he : ((J).comp ((H : C(_, _)).comp L.choose.loop)).Homotopic
      ((J).comp (E L).choose.loop) :=
    (ContinuousMap.Homotopic.refl J).comp
      (ClosedCircleLiftImage.degree_homotopic_equivMapHomeomorph H U hproj hcov b.simple L).2
  exact heq ▸ he

/-- A left-right homeomorphism of the regular covers gives a
degree-preserving bijection on the lifts in each marked class.
The two coordinate changes must induce the same marked curve classes. -/
theorem exists_equiv_geometricLiftsInClass_of_leftRight_homeomorph
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (H : f.regularIterateDomain (A : Set S) 1 ≃ₜ g.regularIterateDomain (B : Set T) 1)
    (hproj : q ∘ H = puncturedHomeomorph α hα ∘ p)
    (hinc : (J).comp (H : C(f.regularIterateDomain (A : Set S) 1, g.regularIterateDomain (B : Set T) 1)) = (puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp I)
    (hclass : ∀ a : CurveRep A,
      UnorientedHomotopic (a.mapMarkedHomeomorph β hβ).loop (a.mapMarkedHomeomorph α hα).loop)
    (hcov : IsCoveringMap q) (a b : CurveRep A) :
    ∃ e : GeometricLiftsInClass hA 1 a b ≃ GeometricLiftsInClass hB 1
      (a.mapMarkedHomeomorph α hα) (b.mapMarkedHomeomorph α hα),
      ∀ L : GeometricLiftsInClass hA 1 a b, (e L).1.choose.degree = L.1.choose.degree := by
  let U := puncturedHomeomorph α hα
  let V := puncturedHomeomorph β hβ
  let Vc : C(puncturedOpens A, puncturedOpens B) := V
  let E := ClosedCircleLiftImage.equivMapHomeomorph (β := b.loop) H U hproj
  have hE (L : ClosedCircleLiftImage p b.loop) :=
    ClosedCircleLiftImage.degree_homotopic_equivMapHomeomorph H U hproj hcov b.simple L
  have hL := markedLiftImage_homotopic_of_leftRight_homeomorph hA hB α β hα hβ H hproj hinc hcov b
  have ha : UnorientedHomotopic (Vc.comp a.loop) (a.mapMarkedHomeomorph α hα).loop := hclass a
  refine ⟨Equiv.subtypeEquiv E (fun L => ?_), fun L => (hE L.1).1⟩
  change UnorientedHomotopic ((I).comp L.choose.loop) a.loop ↔
    UnorientedHomotopic ((J).comp (E L).choose.loop) (a.mapMarkedHomeomorph α hα).loop
  constructor
  · intro ha'
    exact (UnorientedHomotopic.trans (Or.inl (hL L).symm) (ha'.comp_target Vc)).trans ha
  · intro ha'
    apply (unorientedHomotopic_iff_comp_homeomorph V).1
    exact (UnorientedHomotopic.trans (Or.inl (hL L)) ha').trans ha.symm

/-- The extended Thurston matrix is unchanged by such a left-right
coordinate change, with the same indexing of the marked classes. -/
theorem thurstonMatrixExtended_eq_of_leftRight_homeomorph
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (H : f.regularIterateDomain (A : Set S) 1 ≃ₜ g.regularIterateDomain (B : Set T) 1)
    (hproj : q ∘ H = puncturedHomeomorph α hα ∘ p)
    (hinc : (J).comp (H : C(f.regularIterateDomain (A : Set S) 1, g.regularIterateDomain (B : Set T) 1)) = (puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp I)
    (hclass : ∀ a : CurveRep A,
      UnorientedHomotopic (a.mapMarkedHomeomorph β hβ).loop (a.mapMarkedHomeomorph α hα).loop)
    (hcov : IsCoveringMap q) {ι : Type*} (c : ι → CurveRep A) :
    thurstonMatrixExtended hB (fun i => (c i).mapMarkedHomeomorph α hα) =
      thurstonMatrixExtended hA c := by
  ext i j
  obtain ⟨e, hdeg⟩ := exists_equiv_geometricLiftsInClass_of_leftRight_homeomorph
    hA hB α β hα hβ H hproj hinc hclass hcov (c i) (c j)
  unfold thurstonMatrixExtended
  rw [← e.tsum_eq]
  apply tsum_congr
  intro L
  rw [hdeg L]

/-- Stability under essential nonperipheral lifts is preserved by the same
left-right change of coordinates. -/
theorem IsStableCurveFamily.map_leftRight_homeomorph
    (α β : S ≃ₜ T) (hα : B = A.image α) (hβ : B = A.image β)
    (H : f.regularIterateDomain (A : Set S) 1 ≃ₜ g.regularIterateDomain (B : Set T) 1)
    (hproj : q ∘ H = puncturedHomeomorph α hα ∘ p)
    (hinc : (J).comp (H : C(f.regularIterateDomain (A : Set S) 1, g.regularIterateDomain (B : Set T) 1)) = (puncturedHomeomorph β hβ : C(puncturedOpens A, puncturedOpens B)).comp I)
    (hclass : ∀ a : CurveRep A,
      UnorientedHomotopic (a.mapMarkedHomeomorph β hβ).loop (a.mapMarkedHomeomorph α hα).loop)
    (hcov : IsCoveringMap q) {ι : Type*} {c : ι → CurveRep A} (hc : IsStableCurveFamily hA c) :
    IsStableCurveFamily hB (fun i => (c i).mapMarkedHomeomorph α hα) := by
  let U := puncturedHomeomorph α hα
  let V := puncturedHomeomorph β hβ
  let Vc : C(puncturedOpens A, puncturedOpens B) := V
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    apply hc.1
    apply Quotient.sound
    exact (unorientedHomotopic_iff_comp_homeomorph U).1 (Quotient.exact he)
  · intro i j hij
    exact (loopInt_comp_homeomorph U (c i).loop (c j).loop).trans (hc.2.1 i j hij)
  · intro j L targetLoop he hp
    let E := ClosedCircleLiftImage.equivMapHomeomorph (β := (c j).loop) H U hproj
    let K : ClosedCircleLiftImage q ((c j).mapMarkedHomeomorph α hα).loop :=
      ⟨range L.loop, L, rfl⟩
    obtain ⟨C, hC⟩ := E.surjective K
    have hCL : ((J).comp (E C).choose.loop).Homotopic ((J).comp L.loop) := by
      apply (ContinuousMap.Homotopic.refl J).comp
      apply ClosedCircleLift.homotopic_of_range_eq hcov ((c j).mapMarkedHomeomorph α hα).simple
      rw [(E C).range_choose, hC]
    have hL : UnorientedHomotopic (Vc.comp ((I).comp C.choose.loop)) ((J).comp L.loop) :=
      Or.inl ((markedLiftImage_homotopic_of_leftRight_homeomorph
        hA hB α β hα hβ H hproj hinc hcov (c j) C).trans hCL)
    let γ := (I).comp C.choose.loop
    have heC : IsEssentialLoop γ := by
      let P := V.symm
      have h := isEssentialLoop_comp_homeomorph P (hL.essential_iff.2 he)
      have hback : (P : C(puncturedOpens B, puncturedOpens A)).comp (Vc.comp γ) = γ := by
        apply ContinuousMap.ext
        intro z
        exact V.symm_apply_apply (γ z)
      rwa [hback] at h
    have hpC : ¬ IsPeripheralLoop A γ := fun h =>
      hp (hL.peripheral_iff.1 ((isPeripheralLoop_iff_of_marked_homeomorph β hβ γ).2 h))
    obtain ⟨i, hi⟩ := hc.2.2 j C.choose heC hpC
    exact ⟨i, (hL.symm.trans (hi.comp_target Vc)).trans (hclass (c i))⟩

end Thurston
