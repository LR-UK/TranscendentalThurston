module

public import Thurston.Levy.MarkedPuncturedRegularIterate
public import Thurston.Topology.HolomorphicCoverLift

@[expose] public section

/-! # Compatible intermediate holomorphic maps on the actual marked regular tower -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The intervening original iterates written in the corresponding
open regular parts of the marked tower. -/
def markedPuncturedIterateBetween
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) {i j : ℕ} (h : i ≤ j) :
    C(puncturedCompositeOpen (A := A) hf M j, puncturedCompositeOpen (A := A) hf M i) :=
  (markedPuncturedRegularIterateEquiv hf hA M i : ContinuousMap _ _).comp
    ((⟨f.regularIterateBetween (A : Set S) h,
        (f.isCoveringMap_regularIterateBetween (A : Set S) A.finite_toSet hf hs hA h).continuous⟩ :
          ContinuousMap _ _).comp
      (markedPuncturedRegularIterateEquiv hf hA M j).symm)

/-- Projecting to the base through an earlier regular level gives
the same endpoint as the original regular composite. -/
theorem puncturedCompMap_comp_markedPuncturedIterateBetween
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (p : puncturedOpens ((M 0).markImage A))
    {i j : ℕ} (h : i ≤ j) :
    (fun y : puncturedCompositeOpen (A := A) hf M i => puncturedCompMap f M A i p y) ∘
      markedPuncturedIterateBetween hf hs hA M h =
        fun y : puncturedCompositeOpen (A := A) hf M j => puncturedCompMap f M A j p y := by
  let E (k : ℕ) := markedPuncturedRegularIterateEquiv hf hA M k
  let p' (k : ℕ) := fun y : puncturedCompositeOpen (A := A) hf M k => puncturedCompMap f M A k p y
  funext y
  let x := (E j).symm y
  have hxy : E j x = y := (E j).apply_symm_apply y
  change p' i (E i (f.regularIterateBetween (A : Set S) h x)) = p' j y
  rw [← hxy]
  have hComm (k : ℕ) := puncturedCompMap_markedPuncturedRegularIterateEquiv hf hA M k p
  rw [show p' i (E i (f.regularIterateBetween (A : Set S) h x)) =
    markedRegularIterateProjection (f := f) (A := A) (M 0) i
      (f.regularIterateBetween (A : Set S) h x) from congrFun (hComm i) _,
    show p' j (E j x) = markedRegularIterateProjection (f := f) (A := A) (M 0) j x from
      congrFun (hComm j) x]
  exact congrArg (fun z : ↥((A : Set S)ᶜ) => (M 0).puncturedMarking A z)
    (congrFun (f.regularIterateMap_between (A : Set S) h) x)

/-- The same intermediate maps are holomorphic because they lift
holomorphic endpoint maps through holomorphic coverings. -/
theorem mdifferentiable_markedPuncturedIterateBetween
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {i j : ℕ} (h : i ≤ j) (hM : IsPullbackChain f M j)
    (p : puncturedOpens ((M 0).markImage A)) (y : puncturedCompositeOpen (A := A) hf M j) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (markedPuncturedIterateBetween hf hs hA M h) y := by
  have hMi : IsPullbackChain f M i := fun k hk => hM k (hk.trans_le h)
  have hCov : IsCoveringMap (fun x : puncturedCompositeOpen (A := A) hf M i =>
      puncturedCompMap f M A i p x) := isCoveringMap_puncturedCompMap hf hs hA M i p
  exact mdifferentiableAt_of_covering_lift hCov
    (mdifferentiable_puncturedCompositeOpen_projection hf hs hA hMi p)
    (markedPuncturedIterateBetween hf hs hA M h).continuous.continuousAt
    (mdifferentiable_puncturedCompositeOpen_projection hf hs hA hM p y)
    (Eventually.of_forall (congrFun (puncturedCompMap_comp_markedPuncturedIterateBetween hf hs hA M p h)))

end Thurston

