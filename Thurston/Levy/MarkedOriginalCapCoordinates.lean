module

public import Thurston.Levy.MarkedOriginalCapLift
public import Thurston.Topology.MarkedCurveTransport

@[expose] public section

/-! # The same cap loop in the original and pulled-back marking -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Marking the original regular domain gives its ordinary inclusion
into the full marked punctured surface. -/
theorem puncturedMarking_comp_markedRegularOpenToOriginal
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ) :
    (M j).puncturedMarking A ∘ markedRegularOpenToOriginal hf hA M j =
      (Subtype.val : puncturedCompositeOpen (A := A) hf M j → puncturedOpens ((M j).markImage A)) := by
  let e := markedPuncturedRegularIterateEquiv hf hA M j
  funext y
  apply Subtype.ext
  have he := congrArg (fun z : puncturedCompositeOpen (A := A) hf M j => (z.1 : (M j).carrier))
    (e.apply_symm_apply y)
  exact he

/-- The projected level at iterate zero has the identity endpoint
in the full marked punctured surface. -/
theorem puncturedCompositeOpen_projection_zero
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (p : puncturedOpens ((M 0).markImage A)) :
    (fun y : puncturedCompositeOpen (A := A) hf M 0 => puncturedCompMap f M A 0 p y) = Subtype.val := by
  let e := markedPuncturedRegularIterateEquiv hf hA M 0
  funext y
  have h := congrFun (puncturedCompMap_markedPuncturedRegularIterateEquiv hf hA M 0 p) (e.symm y)
  change puncturedCompMap f M A 0 p (e (e.symm y)) =
    (M 0).puncturedMarking A (f.regularIterateMap (A : Set S) 0 (e.symm y)) at h
  rw [e.apply_symm_apply] at h
  have h' := congrFun (puncturedMarking_comp_markedRegularOpenToOriginal hf hA M 0) y
  exact h.trans h'

/-- The original marked cap and its actual marked-coordinate circle
have precisely the same modulus in that marked complex structure. -/
theorem markedMod_of_marked_regular_open_loop
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ)
    (α : C(Circle, puncturedCompositeOpen (A := A) hf M j)) :
    markedMod A (M j) ((markedRegularOpenToOriginal hf hA M j).comp α) =
      curveMod ((ContinuousMap.subtypeVal _).comp α) := by
  have h : ((M j).puncturedMarking A : C(_, _)).comp ((markedRegularOpenToOriginal hf hA M j).comp α) =
      (ContinuousMap.subtypeVal _).comp α := by
    apply ContinuousMap.ext
    intro z
    exact congrFun (puncturedMarking_comp_markedRegularOpenToOriginal hf hA M j) (α z)
  change curveMod (((M j).puncturedMarking A : C(puncturedOpens A, puncturedOpens ((M j).markImage A))).comp ((markedRegularOpenToOriginal hf hA M j).comp α)) = _
  rw [h]

/-- Essentiality of an actual cap in the pulled-back punctured surface
is essentiality of its original marked loop. -/
theorem essential_nonperipheral_of_marked_regular_open_loop
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (j : ℕ)
    (α : C(Circle, puncturedCompositeOpen (A := A) hf M j))
    (hEss : IsEssentialLoop ((ContinuousMap.subtypeVal _).comp α))
    (hPer : ¬ IsPeripheralLoop ((M j).markImage A) ((ContinuousMap.subtypeVal _).comp α)) :
    IsEssentialLoop ((markedRegularOpenToOriginal hf hA M j).comp α) ∧
      ¬ IsPeripheralLoop A ((markedRegularOpenToOriginal hf hA M j).comp α) := by
  let c := (markedRegularOpenToOriginal hf hA M j).comp α
  let e := (M j).puncturedMarking A
  have h : (e : C(_, _)).comp c = (ContinuousMap.subtypeVal _).comp α := by
    apply ContinuousMap.ext
    intro z
    exact congrFun (puncturedMarking_comp_markedRegularOpenToOriginal hf hA M j) (α z)
  have hInv : (e.symm : C(_, _)).comp ((ContinuousMap.subtypeVal _).comp α) = c := by
    rw [← h]
    apply ContinuousMap.ext
    intro z
    exact e.symm_apply_apply (c z)
  refine ⟨hInv ▸ isEssentialLoop_comp_homeomorph e.symm hEss, fun hc => hPer ?_⟩
  rw [← h]
  exact (isPeripheralLoop_iff_of_marked_homeomorph (M j).marking rfl c).2 hc

end Thurston
