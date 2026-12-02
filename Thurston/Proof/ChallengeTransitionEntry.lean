module

public import Thurston.Proof.ChallengeOrbitAndLiftBridge
public import Thurston.Proof.ChallengeModulusAdapter
public import Thurston.Obstruction.GeometricMatrix
public import Thurston.PartialMap.MarkedLiftTransport
public import Thurston.PartialMap.CircleLiftFibreCardinality

@[expose] public section

open Set Function TopologicalSpace
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {Ω : Opens S} {f : S → S} {A : Finset S}

theorem range_comp_inclusion
    {L : C(Circle, ↥((asLocalMap Ω f).regularIterateDomain (A : Set S) 1))} (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S)) :
    range (fun z => (((Thurston.regularDomainInclusion hA 1).comp L) z : S)) =
      (Subtype.val : ↥((asLocalMap Ω f).regularIterateDomain (A : Set S) 1) → S) '' range L := by
  rw [← range_comp]
  rfl

theorem ambient_closedLift (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    {β : C(Circle, ↥((A : Set S)ᶜ))} (L : Thurston.ClosedCircleLift ((asLocalMap Ω f).regularIterateMap (A : Set S) 1) β) :
    ClosedLift Ω f ((ContinuousMap.subtypeVal ((A : Set S)ᶜ)).comp
      ((Thurston.regularDomainInclusion hA 1).comp L.loop))
      ((ContinuousMap.subtypeVal ((A : Set S)ᶜ)).comp β) L.degree :=
  (closedLift_iff_exists_regularCircleLift Ω f A _ _ _).2
    ⟨L, rfl, ContinuousMap.ext fun _ => rfl⟩

variable [IsManifold 𝓘(ℂ) ω S]

/-- The two definitions index a transition entry by the same closed lifts.
The public version takes their images in the ambient surface, and the
internal version takes them in the regular covering domain. -/
def liftImagesEquiv (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    (hCov : IsCoveringMap ((asLocalMap Ω f).regularIterateMap (A : Set S) 1)) (α β : Thurston.CurveRep A) :
    Thurston.GeometricLiftsInClass hA 1 α β ≃ liftImages Ω A f α.loop β.loop := by
  let I := Thurston.regularDomainInclusion hA 1
  let ambient (L : Thurston.GeometricLiftsInClass hA 1 α β) :
      liftImages Ω A f α.loop β.loop := by
    let γ := I.comp L.1.choose.loop
    have hInjective : Injective I := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : ↥((A : Set S)ᶜ) => (z : S)) h)
    have hγ := essentialCurve_of_simple_in_class (fromNativeCurve A α).2
      (hInjective.comp L.1.choose.simple) L.2
    refine ⟨(Subtype.val : ↥((asLocalMap Ω f).regularIterateDomain (A : Set S) 1) → S) '' L.1.1, γ, L.1.choose.degree,
      ambient_closedLift hA L.1.choose, hγ, L.2, ?_⟩
    rw [range_comp_inclusion hA, L.1.range_choose]
  refine Equiv.ofBijective ambient ⟨?_, ?_⟩
  · intro L M h
    apply Subtype.ext
    apply Subtype.ext
    exact Subtype.val_injective.image_injective (congrArg Subtype.val h)
  · intro B
    obtain ⟨γ, d, hLift, -, hClass, hB⟩ := B.2
    obtain ⟨L, -, hLoop⟩ := (closedLift_iff_exists_regularCircleLift Ω f A γ β.loop d).1 hLift
    let C : Thurston.ClosedCircleLiftImage ((asLocalMap Ω f).regularIterateMap (A : Set S) 1) β.loop := ⟨range L.loop, L, rfl⟩
    have hγ : I.comp L.loop = γ := by
      ext z
      exact congrArg (fun g : C(Circle, S) => g z) hLoop
    have hHom := Thurston.ClosedCircleLift.homotopic_of_range_eq
      hCov β.simple (L := L) (M := C.choose) C.range_choose.symm
    have hFirst : (I.comp C.choose.loop).Homotopic (I.comp L.loop) :=
      (ContinuousMap.Homotopic.refl I).comp hHom
    have hClass' : Thurston.UnorientedHomotopic (I.comp C.choose.loop) α.loop := by
      apply Thurston.UnorientedHomotopic.trans (Or.inl hFirst)
      rwa [hγ]
    refine ⟨⟨C, hClass'⟩, Subtype.ext ?_⟩
    change (Subtype.val : ↥((asLocalMap Ω f).regularIterateDomain (A : Set S) 1) → S) '' range L.loop = B.1
    rw [hB, ← hγ, range_comp_inclusion hA]

/-- The public reciprocal fibre counts agree with the native degrees. -/
theorem transitionEntry_eq_native (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ (A : Set S))
    (hCov : IsCoveringMap ((asLocalMap Ω f).regularIterateMap (A : Set S) 1)) {ι : Type*} (Γ : ι → Thurston.CurveRep A) (i j : ι) :
    transitionEntry Ω f (Γ i).loop (Γ j).loop = Thurston.thurstonMatrixExtended hA Γ i j := by
  let α := Γ i
  let β := Γ j
  let e := liftImagesEquiv hA hCov α β
  change (∑' B : liftImages Ω A f α.loop β.loop,
    ((Nat.card {x : S // x ∈ (B : Set S) ∧ f x = (β.loop 1 : S)} : ℕ) : ℝ≥0∞)⁻¹) =
    ∑' L : Thurston.GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹
  rw [← e.tsum_eq]
  congr 1
  funext L
  have hClosed := ambient_closedLift hA L.1.choose
  let γ : Circle → S := fun z => (L.1.choose.loop z : S)
  let b : Circle → S := fun z => (β.loop z : S)
  have hBi : Injective b := Subtype.val_injective.comp β.simple
  have hFi := Thurston.finite_fibre_of_parametrised_circle_lift
    (γ := γ) (β := b) hClosed.2.1 hBi hClosed.1 (fun z => (hClosed.2.2 z).2)
  have hImg : (e L : Set S) = range γ := by
    change (Subtype.val : ↥((asLocalMap Ω f).regularIterateDomain (A : Set S) 1) → S) '' L.1.1 = range γ
    rw [← L.1.range_choose, ← range_comp]
    rfl
  have hCard : Nat.card {x : S // x ∈ (e L : Set S) ∧ f x = b 1} = L.1.choose.degree := by
    rw [hImg]
    exact hFi.2
  exact congrArg (fun d : ℕ => (d : ℝ≥0∞)⁻¹) hCard

end TranscendentalThurston


