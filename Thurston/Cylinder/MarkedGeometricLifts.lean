module

public import Thurston.Cylinder.RayAsymptotic
public import Thurston.Cylinder.CountedCoreSum
public import Thurston.Obstruction.GeometricMatrix
public import Thurston.PartialMap.HomeomorphLiftImages
public import Thurston.PartialMap.SplitLiftImages

@[expose] public section

/-! # The closed core lifts in the ray formula are the geometric iterated lifts -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The target of the regular marked composite is the full initially punctured surface. -/
theorem compMap_mem_markedPunctured (M : ℕ → MarkedStructure S) (k : ℕ)
    {y : (M k).carrier} (hy : y ∈ compDomain f (A : Set S) M k) :
    compMap f M k y ∈ puncturedOpens ((M 0).markImage A) := by
  rw [mem_puncturedOpens_iff]
  have h := (mapsTo_compMap M k) hy
  change compMap f M k y ∉ (M 0).marking '' (A : Set S) at h
  simpa only [MarkedStructure.markImage, ← Finset.mem_coe, Finset.coe_image] using h

/-- The two curve lifts counted at a fixed iterate depth are identified by the
markings, including the relative punctured class and the reciprocal degree. -/
theorem exists_equiv_geometricLiftsInClass_marked
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (M : ℕ → MarkedStructure S) (k : ℕ)
    (p₀ : puncturedOpens ((M 0).markImage A)) (α β : CurveRep A) :
    let V : TopologicalSpace.Opens (M k).carrier :=
      ⟨compDomain f (A : Set S) M k, isOpen_compDomain hf A.finite_toSet.isClosed M k⟩
    let hV := compDomain_subset_markedPunctured hA M k
    let G := compMapU f M k (puncturedOpens ((M 0).markImage A)) p₀
    ∃ e : GeometricLiftsInClass hA k α β ≃
      closedCoreLiftsInClass (G := G) (V := V) (A := (M k).markImage A) hV
        (((M k).puncturedMarking A : C(puncturedOpens A, puncturedOpens ((M k).markImage A))).comp α.loop)
        (((M 0).puncturedMarking A : C(puncturedOpens A, puncturedOpens ((M 0).markImage A))).comp β.loop),
      ∀ L, (e L).1.choose.degree = L.1.choose.degree := by
  intro V hV G
  let T : f.regularIterateDomain (A : Set S) k ≃ₜ V := markedRegularIterateEquiv (A : Set S) M k
  let U := (M 0).puncturedMarking A
  let W := (M k).puncturedMarking A
  let Wc : C(puncturedOpens A, puncturedOpens ((M k).markImage A)) := W
  let Winv : C(puncturedOpens ((M k).markImage A), puncturedOpens A) := W.symm
  let J : C(V, puncturedOpens ((M k).markImage A)) := ⟨inclusion hV, continuous_inclusion hV⟩
  let I : C(f.regularIterateDomain (A : Set S) k, puncturedOpens A) := regularDomainInclusion hA k
  let P := f.regularIterateMap (A : Set S) k
  let Q := fun y : V => G y
  have hUT : Q ∘ T = U ∘ P := by
    funext z
    apply Subtype.ext
    change (G (T z) : (M 0).carrier) = (M 0).marking (f.totalize^[k] (z : S))
    rw [compMapU_val (compMap_mem_markedPunctured M k (T z).2)]
    change compMap f M k ((M k).marking (z : S)) = _
    simp [compMap]
  have hWI : J.comp (T : C(_, _)) = Wc.comp I := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    rfl
  have hcovP := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k
  have hQeq : Q = U ∘ P ∘ T.symm := by
    funext y
    have h := congrFun hUT (T.symm y)
    change Q (T (T.symm y)) = (U ∘ P ∘ T.symm) y at h
    rwa [T.apply_symm_apply] at h
  have hcovQ : IsCoveringMap Q := hQeq.symm ▸ (hcovP.comp_homeomorph T.symm).homeomorph_comp U
  let E := ClosedCircleLiftImage.equivMapHomeomorph (β := β.loop) T U hUT
  have hE (L : ClosedCircleLiftImage P β.loop) :
      (E L).choose.degree = L.choose.degree ∧
        ((T : C(_, _)).comp L.choose.loop).Homotopic (E L).choose.loop :=
    ClosedCircleLiftImage.degree_homotopic_equivMapHomeomorph T U hUT hcovQ β.simple L
  have hclass (L : ClosedCircleLiftImage P β.loop) :
      (Wc.comp (I.comp L.choose.loop)).Homotopic (J.comp (E L).choose.loop) := by
    have h := (ContinuousMap.Homotopic.refl J).comp (hE L).2
    rw [← ContinuousMap.comp_assoc, hWI] at h
    rwa [ContinuousMap.comp_assoc] at h
  refine ⟨Equiv.subtypeEquiv E (fun L => ?_), fun L => (hE L.1).1⟩
  change UnorientedHomotopic (I.comp L.choose.loop) α.loop ↔
    UnorientedHomotopic (J.comp (E L).choose.loop) (Wc.comp α.loop)
  constructor
  · intro h
    have hc := h.comp_target Wc
    exact UnorientedHomotopic.trans (Or.inl (hclass L).symm) hc
  · intro h
    have hh := (UnorientedHomotopic.trans (Or.inl (hclass L)) h).comp_target Winv
    have hW {a : C(Circle, puncturedOpens A)} : Winv.comp (Wc.comp a) = a := by
      apply ContinuousMap.ext
      intro z
      exact W.symm_apply_apply (a z)
    rwa [hW, hW] at hh

end Thurston
