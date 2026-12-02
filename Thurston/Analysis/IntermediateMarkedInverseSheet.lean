module

public import Thurston.Analysis.PuncturedIterateSplit

@[expose] public section

/-! # An inverse sheet projected to an intermediate marked level -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The earlier projection of an actual retained inverse sheet is
itself a holomorphic inverse sheet. Injectivity follows from its
composition with the projection to the original chart. -/
theorem puncturedCompMap_intermediate_inverse_sheet
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {m n : ℕ} (hc : IsPullbackChain f M (m + n))
    (p₀ : puncturedOpens ((M 0).markImage A)) (pₘ : puncturedOpens ((M m).markImage A))
    {b : ℂ → puncturedOpens ((M (m + n)).markImage A)}
    {e : ℂ → puncturedOpens ((M 0).markImage A)} {U : Set ℂ}
    (hb : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hbV : MapsTo b U (puncturedCompositeDomain f M A (m + n)))
    (hproj : EqOn (puncturedCompMap f M A (m + n) p₀ ∘ b) e U)
    (hei : InjOn e U) :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let H := puncturedCompMap f M A m p₀
    let E := puncturedCompositeDomain f M A m
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let a := G ∘ b
    MapsTo b U D ∧ MapsTo a U E ∧ InjOn a U ∧ EqOn (H ∘ a) e U ∧
      ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a z := by
  intro G H E D a
  have hc₁ : IsPullbackChain f (fun k => M (m + k)) n := fun j hj => by
    simpa only [Nat.add_assoc] using hc (m + j) (by omega)
  obtain ⟨hV, hEq⟩ := puncturedCompMap_split_on_regular_domain hA M m n p₀ pₘ
  have hD (z : ℂ) (hz : z ∈ U) : b z ∈ D ∩ G ⁻¹' E := hV ▸ hbV hz
  have he : EqOn (H ∘ a) e U := fun z hz => (hEq (hbV hz)).symm.trans (hproj hz)
  have hai : InjOn a U := fun z hz w hw h => hei hz hw ((he hz).symm.trans
    ((congrArg H h).trans (he hw)))
  refine ⟨fun z hz => (hD z hz).1, fun z hz => (hD z hz).2, hai, he, fun z hz => ?_⟩
  exact (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₁ pₘ (hD z hz).1
    ).1.self_of_nhds.comp z (hb z hz)

end Thurston