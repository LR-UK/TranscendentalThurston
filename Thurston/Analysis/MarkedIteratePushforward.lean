module

public import Thurston.Analysis.PuncturedIterateSplit
public import Thurston.Analysis.ActualIterateCancellation
public import Thurston.Analysis.RegionalPushforwardCancellation

@[expose] public section

/-! # Quadratic pushforward and retained area at intermediate marked levels -/

open Set Filter Function Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Using the same forward-invariant marking at both levels, the
quadratic pushforward of an actual iterate factors exactly. -/
theorem pushforwardQD_puncturedCompMap_split
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {m n : ℕ} (hc : IsPullbackChain f M (m + n))
    (p₀ : puncturedOpens ((M 0).markImage A)) (pₘ : puncturedOpens ((M m).markImage A))
    {r : puncturedOpens ((M (m + n)).markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤)
    [SecondCountableTopology (puncturedOpens ((M (m + n)).markImage A))] :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let H := puncturedCompMap f M A m p₀
    let P := puncturedCompMap f M A (m + n) p₀
    let V := puncturedCompositeDomain f M A (m + n)
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let E := puncturedCompositeDomain f M A m
    pushforwardQD r P V = pushforwardQD (pushforwardQD r G D) H E := by
  intro G H P V D E
  letI : Nonempty (puncturedOpens ((M 0).markImage A)) := ⟨p₀⟩
  have hc₁ : IsPullbackChain f (fun k => M (m + k)) n := fun j hj => by
    simpa only [Nat.add_assoc] using hc (m + j) (by omega)
  have hc₂ : IsPullbackChain f M m := fun j hj => hc j (by omega)
  obtain ⟨hV, heq⟩ := puncturedCompMap_split_on_regular_domain hA M m n p₀ pₘ
  change V = D ∩ G ⁻¹' E at hV
  change EqOn P (H ∘ G) V at heq
  have hO (T : ℕ → MarkedStructure S) (k : ℕ) :
      IsOpen (puncturedCompositeDomain f T A k) :=
    (isOpen_compDomain hf A.finite_toSet.isClosed T k).preimage continuous_subtype_val
  have hG y (hy : y ∈ D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₁ pₘ hy).1.self_of_nhds
  have hH y (hy : y ∈ E) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₂ p₀ hy).1.self_of_nhds
  have hcov : IsCoveringMap (fun y : V => P y) :=
    isCoveringMap_puncturedCompMap hf hs hA M (m + n) p₀
  have hcov' : IsCoveringMap (fun y : V => H (G y)) := by
    rw [← show (fun y : V => P y) = (fun y : V => H (G y)) from funext fun y => heq y.2]
    exact hcov
  have hVO : IsOpen V := hO M (m + n)
  rw [pushforwardQD_congr_on r hVO heq, hV]
  exact pushforwardQD_comp_of_covering hr hrf (hO _ _) (hO _ _) hG hH (hV ▸ hcov')

end Thurston