module

public import Thurston.Analysis.PuncturedRayCoverings
public import Thurston.Analysis.NormalisedTeichFlatArea
public import Thurston.Analysis.ProjectedReferenceAC
public import Thurston.Analysis.RegularPushforwardAC

@[expose] public section

/-! # Absolute continuity for the actual marked pullback ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The actual marked projection is absolutely continuous with
respect to the original flat area. The representative values of the
composite outside its regular domain play no role. -/
theorem actual_ray_projectedArea_absolutelyContinuous
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M N : ℕ → MarkedStructure S} {k : ℕ}
    (hM : IsPullbackChain f M k) (hN : IsPullbackChain f N k)
    (p : puncturedOpens ((M 0).markImage A)) (p' : puncturedOpens ((N 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ}
    {r : puncturedOpens ((N 0).markImage A) → ℂ → ℂ}
    {η : puncturedOpens ((N k).markImage A) → ℂ → ℂ} (hη : IsHolQuadDiff η)
    {u t : ℝ}
    (hT : IsTeichmullerMap
      (((M 0).puncturedMarking A).symm.trans ((N 0).puncturedMarking A)) q r u)
    (hK : (1 + u) / (1 - u) = Real.exp (2 * t))
    [MeasurableSpace (puncturedOpens ((M 0).markImage A))]
    [BorelSpace (puncturedOpens ((M 0).markImage A))]
    [MeasurableSpace (puncturedOpens ((M k).markImage A))]
    [BorelSpace (puncturedOpens ((M k).markImage A))]
    [MeasurableSpace (puncturedOpens ((N 0).markImage A))]
    [BorelSpace (puncturedOpens ((N 0).markImage A))]
    [MeasurableSpace (puncturedOpens ((N k).markImage A))]
    [BorelSpace (puncturedOpens ((N k).markImage A))]
    [SecondCountableTopology (puncturedOpens ((M 0).markImage A))]
    [SecondCountableTopology (puncturedOpens ((N 0).markImage A))]
    [SecondCountableTopology (puncturedOpens ((N k).markImage A))]
    [Nonempty (puncturedOpens ((M 0).markImage A))]
    [Nonempty (puncturedOpens ((N 0).markImage A))]
    [Nonempty (puncturedOpens ((N k).markImage A))]
    (c : ℝ≥0∞) :
    let ψ := ((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)
    let G := puncturedCompMap f M A k p
    let V := puncturedRegularRayDomain f A M k p q
    rayProjectedArea G V (c • Measure.map ψ.symm (quadAreaMeasure η)) ≪ quadAreaMeasure q := by
  intro ψ G V
  let φ := ((M 0).puncturedMarking A).symm.trans ((N 0).puncturedMarking A)
  let G' := puncturedCompMap f N A k p'
  let V' := puncturedRegularRayDomain f A N k p' r
  let R := (Real.exp (-(2 * t)) : ℂ) • r
  have hR : IsHolQuadDiff R := (holQuadDiffSubmodule _).smul_mem _ hT.terminal
  have hCne : (Real.exp (-(2 * t)) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-(2 * t))
  have hVImage : V' = ψ '' V := by
    ext z
    constructor
    · intro hz
      refine ⟨ψ.symm z, ?_, ψ.apply_symm_apply z⟩
      apply (punctured_regular_ray_mem_iff (f := f) (k := k) p p' hT (ψ.symm z)).1
      change ψ (ψ.symm z) ∈ V'
      rwa [ψ.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact (punctured_regular_ray_mem_iff (f := f) (k := k) p p' hT y).2 hy
  obtain ⟨hVo, hVG⟩ := puncturedRegularRayDomain_geometry hf hs hA hM p hT.initial
  obtain ⟨-, hV'G⟩ := puncturedRegularRayDomain_geometry hf hs hA hN p' hT.terminal
  have hComm (x) (hx : x ∈ V) : G' (ψ x) = φ (G x) :=
    puncturedCompMap_comp_markings M N k p p' x hx.1
  letI : T2Space (M 0).carrier := (M 0).marking.t2Space
  letI : ConnectedSpace (M 0).carrier := (M 0).marking.surjective.connectedSpace (M 0).marking.continuous
  letI : ConnectedSpace (puncturedOpens ((M 0).markImage A)) :=
    LZBridge.connectedSpace_puncturedOpens _
  have hArea : Measure.map φ.symm (quadAreaMeasure R) = quadAreaMeasure q :=
    map_quadAreaMeasure_symm_normalised_teichmuller hT hK
  let D := {z : puncturedOpens ((N k).markImage A) |
    (z : (N k).carrier) ∈ compDomain f (A : Set S) N k}
  have hD : IsOpen D := (isOpen_compDomain hf A.finite_toSet.isClosed N k).preimage continuous_subtype_val
  have hCov : IsCoveringMap (fun z : D => G' z) := isCoveringMap_puncturedCompMap hf hs hA N k p'
  have hHol (z : puncturedOpens ((N k).markImage A)) (hz : z ∈ D) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' z :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hN p' hz).1.self_of_nhds
  have hEq : D ∩ G' ⁻¹' {x | IsRegularPoint R x} = V' := by
    ext z
    exact and_congr_right fun _ => s26_isRegularPoint_smul hCne (G' z)
  have hAC : rayProjectedArea G' V' (quadAreaMeasure η) ≪ quadAreaMeasure R := by
    rw [rayProjectedArea, ← hEq]
    exact map_restrict_quadAreaMeasure_absolutelyContinuous hR hη hD hCov hHol
  exact rayProjectedArea_reference_absolutelyContinuous ψ φ (quadAreaMeasure η) c
    hVo.measurableSet hVImage (fun _ h => (hVG _ h).continuousAt.continuousWithinAt)
    (fun _ h => (hV'G _ h).continuousAt.continuousWithinAt) hComm hArea hAC

end Thurston
