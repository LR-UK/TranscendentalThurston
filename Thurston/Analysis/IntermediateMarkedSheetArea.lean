module

public import Thurston.Analysis.MarkedIteratePushforward

@[expose] public section

/-! # Definite area on the earlier projection of a retained sheet -/

open Set Filter Function Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The image of a retained region at an intermediate marked level
loses at most the total angular and exterior loss of the full iterate. -/
theorem intermediate_marked_region_area_le_angular_defect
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
    [BorelSpace (puncturedOpens ((M (m + n)).markImage A))]
    [MeasurableSpace (puncturedOpens ((M 0).markImage A))]
    [BorelSpace (puncturedOpens ((M 0).markImage A))]
    {B : Set (puncturedOpens ((M (m + n)).markImage A))}
    {W : Set (puncturedOpens ((M m).markImage A))} (hW : MeasurableSet W)
    (hB : B ⊆ (puncturedCompMap f (fun k => M (m + k)) A n pₘ) ⁻¹' W ∩
      puncturedCompositeDomain f (fun k => M (m + k)) A n) :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let P := puncturedCompMap f M A (m + n) p₀
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let U := puncturedRegularRayDomain f A M (m + n) p₀ q
    (quadAreaMeasure r).real B ≤ (quadAreaMeasure (pushforwardQD r G D)).real W +
      ((quadDiffNorm r).toReal - ∫ y in U, liftedQuadraticPhase q r P U y ∂quadAreaMeasure r) := by
  intro G P D U
  let H := puncturedCompMap f M A m p₀
  let V := puncturedCompositeDomain f M A (m + n)
  let E := puncturedCompositeDomain f M A m
  letI : Nonempty (puncturedOpens ((M 0).markImage A)) := ⟨p₀⟩
  letI : Nonempty (puncturedOpens ((M m).markImage A)) := ⟨pₘ⟩
  have hc₁ : IsPullbackChain f (fun k => M (m + k)) n := fun j hj => by
    simpa only [Nat.add_assoc] using hc (m + j) (by omega)
  have hc₂ : IsPullbackChain f M m := fun j hj => hc j (by omega)
  have hD : IsOpen D := (isOpen_compDomain hf A.finite_toSet.isClosed (fun k => M (m + k)) n).preimage continuous_subtype_val
  have hE : IsOpen E := (isOpen_compDomain hf A.finite_toSet.isClosed M m).preimage continuous_subtype_val
  have hdG y (hy : y ∈ D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₁ pₘ hy).1.self_of_nhds
  have hdH y (hy : y ∈ E) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₂ p₀ hy).1.self_of_nhds
  have hCovG : IsCoveringMap (fun y : D => G y) :=
    isCoveringMap_puncturedCompMap hf hs hA (fun k => M (m + k)) n pₘ
  have hCovH : IsCoveringMap (fun y : E => H y) := isCoveringMap_puncturedCompMap hf hs hA M m p₀
  have hPush : IsHolQuadDiff (pushforwardQD r G D) := isHolQuadDiff_pushforwardQD hr hrf hD hCovG hdG
  have hPushFin : quadDiffNorm (pushforwardQD r G D) ≠ ⊤ :=
    ((quadDiffNorm_pushforwardQD_le hr hrf hD hCovG hdG).trans_lt hrf.lt_top).ne
  have hSplit : pushforwardQD r P V = pushforwardQD (pushforwardQD r G D) H E :=
    pushforwardQD_puncturedCompMap_split hf hs hA hc p₀ pₘ hr hrf
  have hComp := quadDiffNorm_pushforwardQD_le hPush hPushFin hE hCovH hdH
  rw [← hSplit] at hComp
  have hReal := ENNReal.toReal_mono hPushFin hComp
  have hArea := quadAreaMeasure_real_region_le_pushforward_add_total_loss hr hrf hD hCovG hdG hW hB
  have hDef := actual_iterate_area_loss_le_angular_defect hf hs hA hc p₀ hq hr hrf
  change (quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r P V)).toReal ≤ _ at hDef
  linarith

end Thurston