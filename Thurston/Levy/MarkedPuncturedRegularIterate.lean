module

public import Thurston.Levy.ActualIterateLimitCovers
public import Thurston.Analysis.PuncturedIterateSplit
public import Thurston.Analysis.HolomorphicPullbackNorm

@[expose] public section

/-! # The native and marked descriptions of the same regular iterate -/

open Set Function Filter Topology LiZhongQC SurfaceDynamics
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The actual regular domain as an open Riemann surface in the
marked punctured surface at that iterate level. -/
def puncturedCompositeOpen (hf : Continuous f.map) (M : ℕ → MarkedStructure S) (k : ℕ) :
    TopologicalSpace.Opens (puncturedOpens ((M k).markImage A)) :=
  ⟨puncturedCompositeDomain f M A k,
    (isOpen_compDomain hf A.finite_toSet.isClosed M k).preimage continuous_subtype_val⟩

/-- Both regular domains describe the same points in the respective
markings. This homeomorphism transports the stabilization tests to the
actual open Riemann surfaces where the differentials are defined. -/
def markedPuncturedRegularIterateEquiv
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (k : ℕ) :
    f.regularIterateDomain (A : Set S) k ≃ₜ puncturedCompositeOpen (A := A) hf M k := by
  classical
  let U := puncturedCompositeOpen (A := A) hf M k
  let Y := puncturedOpens ((M k).markImage A)
  let D := compDomain f (A : Set S) M k
  have hY (x : D) : (x : (M k).carrier) ∈ (Y : Set (M k).carrier) := by
    have hx : (M k).marking.symm (x : (M k).carrier) ∈ f.regularIterateDomain (A : Set S) k := x.2
    have hnot := f.regularIterateDomain_subset_compl hA k hx
    change (x : (M k).carrier) ∉ ((M k).markImage A : Set (M k).carrier)
    rw [MarkedStructure.markImage, Finset.coe_image]
    rintro ⟨y, hy, he⟩
    exact hnot (((M k).marking.eq_symm_apply.2 he) ▸ hy)
  let e : D ≃ₜ U :=
    { toFun := fun x => ⟨⟨x, hY x⟩, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (markedRegularIterateEquiv (A : Set S) M k).trans e

/-- The marked iterate map is the actual regular endpoint projection
after passing to the open Riemann surface at level `k`. -/
theorem puncturedCompMap_markedPuncturedRegularIterateEquiv
    (hf : Continuous f.map) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (k : ℕ) (p : puncturedOpens ((M 0).markImage A)) :
    (fun x : puncturedCompositeOpen (A := A) hf M k => puncturedCompMap f M A k p x)
      ∘ markedPuncturedRegularIterateEquiv hf hA M k =
    markedRegularIterateProjection (f := f) (A := A) (M 0) k := by
  funext x
  let y := markedPuncturedRegularIterateEquiv hf hA M k x
  apply Subtype.ext
  change (compMapU f M k _ p (y : puncturedOpens ((M k).markImage A)) : (M 0).carrier) =
      (M 0).marking (f.totalize^[k] (x : S))
  rw [compMapU_val (compMap_mem_markedPunctured M k y.2)]
  change compMap f M k ((M k).marking (x : S)) = _
  simp [compMap]

/-- The marked regular projection is holomorphic at every point of
its open source. -/
theorem mdifferentiable_puncturedCompositeOpen_projection
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hM : IsPullbackChain f M k)
    (p : puncturedOpens ((M 0).markImage A)) (x : puncturedCompositeOpen (A := A) hf M k) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y : puncturedCompositeOpen (A := A) hf M k => puncturedCompMap f M A k p y) x :=
  ((puncturedCompMap_holomorphic_locallyInjective hf hs hA hM p x.2).1.self_of_nhds).comp x
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

end Thurston

