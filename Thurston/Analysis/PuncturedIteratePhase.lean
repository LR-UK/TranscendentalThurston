module

public import Thurston.Analysis.ActualIterateCancellation
public import Thurston.Analysis.PuncturedIterateSplit

@[expose] public section

/-! # The phase on the full punctured iterate domain -/

open Set Filter Function Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- For the actual covering, the signed phase is measurable on the full
domain. Fibres over zeros of the reference differential contribute zero
to its integral. -/
theorem puncturedCompMap_full_phase
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p : puncturedOpens ((M 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : puncturedOpens ((M k).markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    [SecondCountableTopology (puncturedOpens ((M k).markImage A))]
    [MeasurableSpace (puncturedOpens ((M k).markImage A))]
    [BorelSpace (puncturedOpens ((M k).markImage A))] :
    let G := puncturedCompMap f M A k p
    let U := puncturedRegularRayDomain f A M k p q
    let V := puncturedCompositeDomain f M A k
    Measurable (liftedQuadraticPhase q r G V) ∧
      (∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r) =
        ∫ y in U, liftedQuadraticPhase q r G U y ∂quadAreaMeasure r := by
  intro G U V
  have hV : IsOpen V := (isOpen_compDomain hf A.finite_toSet.isClosed M k).preimage continuous_subtype_val
  obtain ⟨hU, hG⟩ := puncturedRegularRayDomain_geometry hf hs hA hc p hq
  have hUV : U ⊆ V := fun _ hy => hy.1
  have hZ (y : puncturedOpens ((M k).markImage A)) (hy : y ∈ V \ U) :
      liftQD q G y (chartAt ℂ y y) = 0 := by
    have hq0 : q (G y) (chartAt ℂ (G y) (G y)) = 0 := by
      by_contra hn
      exact hy.2 ⟨hy.1, hn⟩
    unfold liftQD
    rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y), hq0, zero_mul]
  have hNZ (y : puncturedOpens ((M k).markImage A)) (hy : y ∈ U) :
      liftQD q G y (chartAt ℂ y y) ≠ 0 := by
    obtain ⟨hd, hinj⟩ := puncturedCompMap_holomorphic_locallyInjective hf hs hA hc p hy.1
    exact liftQD_ne_zero_of_injOn hq hd hinj hy.2
  have hEq := liftedQuadraticPhase_eq_of_subset_of_zero_on_sdiff q r G hUV hZ
  refine ⟨hEq.symm ▸ measurable_liftedQuadraticPhase hq hr hU hG hNZ, ?_⟩
  rw [hEq, ← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y ∈ U
    · rw [indicator_of_mem (hUV hy), indicator_of_mem hy]
    · by_cases hv : y ∈ V
      · rw [indicator_of_mem hv, indicator_of_notMem hy]
        exact indicator_of_notMem hy _
      · rw [indicator_of_notMem hv, indicator_of_notMem hy]

end Thurston