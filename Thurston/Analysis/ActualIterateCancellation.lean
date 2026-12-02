module

public import Thurston.Analysis.RestrictedPhaseCancellation
public import Thurston.Analysis.PuncturedRayCoverings

@[expose] public section

/-! # Cancellation of the full actual marked iterate -/

open Set Filter Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The full actual iterate, including the fibres over zeros of
the reference differential, loses at most the measured angular
and exterior area loss on the nonzero reference locus. -/
theorem actual_iterate_area_loss_le_angular_defect
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p : puncturedOpens ((M 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : puncturedOpens ((M k).markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤)
    [SecondCountableTopology (puncturedOpens ((M 0).markImage A))]
    [SecondCountableTopology (puncturedOpens ((M k).markImage A))]
    [MeasurableSpace (puncturedOpens ((M k).markImage A))]
    [BorelSpace (puncturedOpens ((M k).markImage A))] :
    let G := puncturedCompMap f M A k p
    let U := puncturedRegularRayDomain f A M k p q
    let V := {y : puncturedOpens ((M k).markImage A) |
      (y : (M k).carrier) ∈ compDomain f (A : Set S) M k}
    (quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r G V)).toReal ≤
      (quadDiffNorm r).toReal - ∫ y in U, liftedQuadraticPhase q r G U y ∂quadAreaMeasure r := by
  intro G U V
  letI : Nonempty (puncturedOpens ((M 0).markImage A)) := ⟨p⟩
  have hCov : IsCoveringMap (fun y : V => G y) := isCoveringMap_puncturedCompMap hf hs hA M k p
  have hV : IsOpen V := (isOpen_compDomain hf A.finite_toSet.isClosed M k).preimage continuous_subtype_val
  have hG (y : puncturedOpens ((M k).markImage A)) (hy : y ∈ V) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc p hy).1.self_of_nhds
  have hU : IsOpen U := (puncturedRegularRayDomain_geometry hf hs hA hc p hq).1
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
  exact area_loss_pushforward_le_restricted_phase_defect hq hr hrf hU.measurableSet hV hUV
    hCov hG hZ (measurable_liftedQuadraticPhase hq hr hU (fun y hy => hG y (hUV hy)) hNZ)

end Thurston

