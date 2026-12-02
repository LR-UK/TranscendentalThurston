module

public import Thurston.Proof.ChallengeTransitionEntry
public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Obstruction.CylinderMatrixWeight
public import Thurston.Topology.SphereAxisPacking
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {Ω : Opens S} {f : S → S} {A : Finset S}

private theorem spectralRadius_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (M : Matrix I I ℂ) :
    spectralRadius ℂ (A := Matrix J J ℂ) (fun j k => M (e.symm j) (e.symm k)) =
      spectralRadius ℂ M := by
  change spectralRadius ℂ (Matrix.reindexAlgEquiv ℂ ℂ e M) = spectralRadius ℂ M
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq]

/-- Changing the parametrisations of the multicurve classes preserves
stability, including the test over all one-step essential lifts. -/
theorem nativeStableCurveFamily_congr
    (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    (hCov : IsCoveringMap ((asLocalMap Ω f).regularIterateMap (A : Set S) 1))
    {I : Type*} {c d : I → CurveRep A}
    (he : ∀ i, UnorientedHomotopic (c i).loop (d i).loop)
    (hc : IsStableCurveFamily hA c) : IsStableCurveFamily hA d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply hc.1
    exact (Quotient.sound (he i)).trans (h.trans (Quotient.sound (he j)).symm)
  · intro i j hij
    rw [← loopInt_congr (he i) (he j)]
    exact hc.2.1 i j hij
  · intro j L
    dsimp only
    intro hEss hNon
    let C : ClosedCircleLiftImage ((asLocalMap Ω f).regularIterateMap (A : Set S) 1) (d j).loop :=
      ⟨range L.loop, L, rfl⟩
    obtain ⟨e, hE⟩ := ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic
      hCov (d j).simple (c j).simple (UnorientedHomotopic.symm (he j))
    let inc := regularDomainInclusion hA 1
    have hSame : UnorientedHomotopic (inc.comp L.loop) (inc.comp (e C).choose.loop) := by
      have hr := ClosedCircleLift.homotopic_of_range_eq hCov (d j).simple
        (L := C.choose) (M := L) C.range_choose
      exact (UnorientedHomotopic.trans (Or.inl hr) (hE C).2).comp_target inc
    have hinj : Injective inc := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : ↥((A : Set S)ᶜ) => (z : S)) h)
    have hSim : Injective (inc.comp L.loop) := hinj.comp L.simple
    have hSim' : Injective (inc.comp (e C).choose.loop) := hinj.comp (e C).choose.simple
    have hEss' := essentialCurve_of_simple_in_class ⟨hSim, hEss, hNon⟩ hSim'
      (UnorientedHomotopic.symm hSame)
    obtain ⟨i, hi⟩ := hc.2.2 j (e C).choose hEss'.2.1 hEss'.2.2
    exact ⟨i, hSame.trans (hi.trans (he i))⟩

private theorem nativeMatrixEntry_congr
    (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    (hf : Continuous (asLocalMap Ω f).map) (hsing : (asLocalMap Ω f).singularValues ⊆ (A : Set S))
    {I : Type*} {c d : I → CurveRep A}
    (he : ∀ i, UnorientedHomotopic (c i).loop (d i).loop) (i j : I) :
    thurstonMatrixExtended hA c i j = thurstonMatrixExtended hA d i j := by
  obtain ⟨e, heD⟩ := exists_equiv_geometricLiftsInClass_targetHomotopy hA hf hsing 1 (c i) (he j)
  let e' : GeometricLiftsInClass hA 1 (c i) (d j) ≃ GeometricLiftsInClass hA 1 (d i) (d j) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun L => ⟨fun h => h.trans (he i),
      fun h => h.trans (UnorientedHomotopic.symm (he i))⟩)
  let E := e.trans e'
  change (∑' L : GeometricLiftsInClass hA 1 (c i) (c j), ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) =
    ∑' L : GeometricLiftsInClass hA 1 (d i) (d j), ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹
  rw [← E.tsum_eq]
  congr 1
  funext L
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (heD L).symm

/-- The ambient simple closed lifts and the internal regular-cover
lifts give the same obstruction. Hyperbolic axes give simultaneous
disjoint simple representatives for the reverse conversion. -/
theorem hasThurstonObstruction_iff_native
    (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    (hf : Continuous (asLocalMap Ω f).map)
    (hsing : (asLocalMap Ω f).singularValues ⊆ (A : Set S))
    {p : ℂ → S} (hp : MS.IsHoloDiscCover (A : Set S) p) :
    HasThurstonObstruction Ω A f ↔ Thurston.HasThurstonObstruction hA := by
  classical
  have hCov := (asLocalMap Ω f).isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA 1
  constructor
  · rintro ⟨n, Γ, hEss, hDis, hStable, hFin, hR⟩
    let c (i : Fin n) := toNativeCurve A ⟨Γ i, hEss i⟩
    have hE (i j : Fin n) := transitionEntry_eq_native hA hCov c i j
    have hC : IsStableCurveFamily hA c := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j he
        by_contra hn
        exact (hDis i j hn).2 (Quotient.exact he)
      · intro i j hij
        exact loopInt_eq_zero_iff_exists_disjoint.2
          ⟨Γ i, Γ j, ContinuousMap.Homotopic.refl _,
            ContinuousMap.Homotopic.refl _, (hDis i j hij).1⟩
      · intro j L
        dsimp only
        intro hE hN
        let k := (regularDomainInclusion hA 1).comp L.loop
        have hInjective : Injective k := by
          intro x y h
          exact L.simple (Subtype.ext (congrArg (fun z : ↥((A : Set S)ᶜ) => (z : S)) h))
        exact hStable j k L.degree (ambient_closedLift hA L) ⟨hInjective, hE, hN⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin n), inferInstance, inferInstance, c ∘ e.symm, ?_, ?_, ?_⟩
    · refine ⟨hC.1.comp e.symm.injective, fun i j hij => hC.2.1 _ _ (fun h => hij (e.symm.injective h)), ?_⟩
      intro j L
      dsimp only
      intro hE hN
      obtain ⟨i, hi⟩ := hC.2.2 (e.symm j) L hE hN
      exact ⟨e i, by simpa only [comp_apply, e.symm_apply_apply] using hi⟩
    · intro i j
      exact (hE (e.symm i) (e.symm j)) ▸ hFin (e.symm i) (e.symm j)
    · let M : Matrix (Fin n) (Fin n) ℂ :=
        fun i j => ((transitionEntry Ω f (Γ i) (Γ j)).toReal : ℂ)
      have hEntries : ((thurstonMatrix hA (c ∘ e.symm)).map (↑) :
          Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) ℂ) =
          (fun i j => M (e.symm i) (e.symm j) : Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) ℂ) := by
        ext i j
        exact congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ)) (hE (e.symm i) (e.symm j)).symm
      rw [hEntries, spectralRadius_reindex e M]
      exact hR
  · rintro ⟨I, hF, hD, c, hC, hFin, hR⟩
    letI : Fintype I := hF
    letI : DecidableEq I := hD
    let a (i : I) : SimpleClass A := Quotient.mk _ (c i)
    obtain ⟨d, hd, hDis⟩ := exists_disjoint_representatives_of_pairwise_int_eq_zero hp a hC.1 hC.2.1
    have hClass (i : I) : UnorientedHomotopic (c i).loop (d i).loop :=
      Quotient.exact (hd i).symm
    have hStable := nativeStableCurveFamily_congr hA hCov hClass hC
    let e := Fintype.equivFin I
    let Γ (j : Fin (Fintype.card I)) := (d (e.symm j)).loop
    have hE (i j : I) : transitionEntry Ω f (d i).loop (d j).loop = thurstonMatrixExtended hA c i j :=
      (transitionEntry_eq_native hA hCov d i j).trans (nativeMatrixEntry_congr hA hf hsing hClass i j).symm
    refine ⟨_, Γ, fun i => (fromNativeCurve A (d (e.symm i))).2, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hij' : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      exact ⟨hDis _ _ hij', fun h => hij' (hStable.1 (Quotient.sound h))⟩
    · intro j γ k hLift hγ
      obtain ⟨L, -, hL⟩ := (closedLift_iff_exists_regularCircleLift Ω f A γ (Γ j) k).1 hLift
      have hLoop : (regularDomainInclusion hA 1).comp L.loop = γ := by
        ext z
        exact congrArg (fun g : C(Circle, S) => g z) hL
      have hEss : IsEssentialLoop ((regularDomainInclusion hA 1).comp L.loop) := hLoop ▸ hγ.2.1
      have hNon : ¬ IsPeripheralLoop A ((regularDomainInclusion hA 1).comp L.loop) := hLoop ▸ hγ.2.2
      obtain ⟨i, hi⟩ := hStable.2.2 (e.symm j) L hEss hNon
      refine ⟨e i, ?_⟩
      change UnorientedHomotopic γ (d (e.symm (e i))).loop
      rwa [e.symm_apply_apply, ← hLoop]
    · intro i j
      exact fun he => hFin (e.symm i) (e.symm j) ((hE _ _).symm.trans he)
    · let M := ((thurstonMatrix hA c).map (↑) : Matrix I I ℂ)
      have hEntries : (fun i j => ((transitionEntry Ω f (Γ i) (Γ j)).toReal : ℂ) :
          Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ) =
          (fun i j => M (e.symm i) (e.symm j) :
          Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ) := by
        ext i j
        exact congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ)) (hE _ _)
      rw [hEntries, spectralRadius_reindex e M]
      exact hR

end TranscendentalThurston


