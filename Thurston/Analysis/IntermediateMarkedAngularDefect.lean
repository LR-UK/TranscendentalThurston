module

public import Thurston.Analysis.MarkedIteratePushforward
public import Thurston.Analysis.PuncturedIteratePhase
public import Thurston.Analysis.PushforwardAngularMonotonicity

@[expose] public section

/-! # Angular alignment at every earlier level of an actual iterate -/

open Set Filter Function Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Pushing to an intermediate level cannot increase the total
angular loss relative to the differential on the original target.
The loss at the deepest level is the one on the nonzero reference
locus from the calibrated measure. -/
theorem intermediate_marked_angular_defect_le
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {m n : ℕ} (hc : IsPullbackChain f M (m + n))
    (p₀ : puncturedOpens ((M 0).markImage A)) (pₘ : puncturedOpens ((M m).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : puncturedOpens ((M (m + n)).markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤)
    [SecondCountableTopology (puncturedOpens ((M 0).markImage A))]
    [SecondCountableTopology (puncturedOpens ((M m).markImage A))]
    [SecondCountableTopology (puncturedOpens ((M (m + n)).markImage A))]
    [Nonempty (puncturedOpens ((M (m + n)).markImage A))]
    [MeasurableSpace (puncturedOpens ((M m).markImage A))]
    [BorelSpace (puncturedOpens ((M m).markImage A))]
    [MeasurableSpace (puncturedOpens ((M (m + n)).markImage A))]
    [BorelSpace (puncturedOpens ((M (m + n)).markImage A))] :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let H := puncturedCompMap f M A m p₀
    let P := puncturedCompMap f M A (m + n) p₀
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let E := puncturedCompositeDomain f M A m
    let U := puncturedRegularRayDomain f A M (m + n) p₀ q
    let s := pushforwardQD r G D
    IsHolQuadDiff s ∧ quadDiffNorm s ≤ quadDiffNorm r ∧ Measurable (liftedQuadraticPhase q s H E) ∧
      (quadDiffNorm s).toReal - (∫ y in E, liftedQuadraticPhase q s H E y ∂quadAreaMeasure s) ≤
        (quadDiffNorm r).toReal - ∫ y in U, liftedQuadraticPhase q r P U y ∂quadAreaMeasure r := by
  intro G H P D E U s
  let V := puncturedCompositeDomain f M A (m + n)
  letI : Nonempty (puncturedOpens ((M 0).markImage A)) := ⟨p₀⟩
  letI : Nonempty (puncturedOpens ((M m).markImage A)) := ⟨pₘ⟩
  have hc₁ : IsPullbackChain f (fun k => M (m + k)) n := fun j hj => by
    simpa only [Nat.add_assoc] using hc (m + j) (by omega)
  have hc₂ : IsPullbackChain f M m := fun j hj => hc j (by omega)
  have hO (T : ℕ → MarkedStructure S) (k : ℕ) :
      IsOpen (puncturedCompositeDomain f T A k) :=
    (isOpen_compDomain hf A.finite_toSet.isClosed T k).preimage continuous_subtype_val
  have hdG y (hy : y ∈ D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₁ pₘ hy).1.self_of_nhds
  have hdH y (hy : y ∈ E) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₂ p₀ hy).1.self_of_nhds
  have hdP y (hy : y ∈ V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc p₀ hy).1.self_of_nhds
  have hCovG : IsCoveringMap (fun y : D => G y) :=
    isCoveringMap_puncturedCompMap hf hs hA (fun k => M (m + k)) n pₘ
  have hCovH : IsCoveringMap (fun y : E => H y) := isCoveringMap_puncturedCompMap hf hs hA M m p₀
  have hCovP : IsCoveringMap (fun y : V => P y) := isCoveringMap_puncturedCompMap hf hs hA M (m + n) p₀
  have hD : IsOpen D := hO (fun k => M (m + k)) n
  have hE : IsOpen E := hO M m
  have hV : IsOpen V := hO M (m + n)
  have hS : IsHolQuadDiff s := isHolQuadDiff_pushforwardQD hr hrf hD hCovG hdG
  have hNorm : quadDiffNorm s ≤ quadDiffNorm r := quadDiffNorm_pushforwardQD_le hr hrf hD hCovG hdG
  have hFin : quadDiffNorm s ≠ ⊤ := (hNorm.trans_lt hrf.lt_top).ne
  have hEq : pushforwardQD r P V = pushforwardQD s H E :=
    pushforwardQD_puncturedCompMap_split hf hs hA hc p₀ pₘ hr hrf
  obtain ⟨hΦP, hInt⟩ := puncturedCompMap_full_phase hf hs hA hc p₀ hq hr
  have hΦH : Measurable (liftedQuadraticPhase q s H E) :=
    (puncturedCompMap_full_phase hf hs hA hc₂ p₀ hq hS).1
  have hDef := angular_defect_le_of_eq_pushforward hq hr hrf hS hFin hV hCovP hdP hE hCovH hdH
    hΦP hΦH hEq hNorm
  change (∫ y in V, liftedQuadraticPhase q r P V y ∂quadAreaMeasure r) =
    ∫ y in U, liftedQuadraticPhase q r P U y ∂quadAreaMeasure r at hInt
  rw [hInt] at hDef
  exact ⟨hS, hNorm, hΦH, hDef⟩

end Thurston