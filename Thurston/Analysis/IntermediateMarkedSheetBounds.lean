module

public import Thurston.Analysis.IntermediateMarkedAngularDefect
public import Thurston.Analysis.IntermediateMarkedInverseSheet
public import Thurston.Analysis.IntermediateMarkedSheetArea
public import Thurston.Analysis.InverseSheetAngularDefect

@[expose] public section

/-! # The same error controls area and alignment on all earlier sheets -/

open Set Filter Function Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- On any smaller region of the retained chart, the actual
intermediate sheet has positive area up to the deepest angular
loss, and its own angular loss is bounded by the same quantity. -/
theorem projected_marked_sheet_area_and_angular_bounds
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
    [MeasurableSpace (puncturedOpens ((M 0).markImage A))]
    [BorelSpace (puncturedOpens ((M 0).markImage A))]
    [MeasurableSpace (puncturedOpens ((M m).markImage A))]
    [BorelSpace (puncturedOpens ((M m).markImage A))]
    [MeasurableSpace (puncturedOpens ((M (m + n)).markImage A))]
    [BorelSpace (puncturedOpens ((M (m + n)).markImage A))]
    {b : ℂ → puncturedOpens ((M (m + n)).markImage A)}
    {e : ℂ → puncturedOpens ((M 0).markImage A)} {U W : Set ℂ}
    (hU : IsOpen U) (hW : MeasurableSet W) (hWU : W ⊆ U)
    (hb : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (he : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hbV : MapsTo b U (puncturedCompositeDomain f M A (m + n)))
    (hproj : EqOn (puncturedCompMap f M A (m + n) p₀ ∘ b) e U)
    (hei : InjOn e U) :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let P := puncturedCompMap f M A (m + n) p₀
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let V := puncturedRegularRayDomain f A M (m + n) p₀ q
    let s := pushforwardQD r G D
    let a := G ∘ b
    let δ := (quadDiffNorm r).toReal - ∫ y in V, liftedQuadraticPhase q r P V y ∂quadAreaMeasure r
    let R (z : ℂ) := pbQD s a z z
    let L := ∫ z in W, ‖R z‖ - quadraticProjection (pbQD q e z z) (R z)
    (quadAreaMeasure r).real (b '' W) ≤ (quadAreaMeasure s).real (a '' W) + δ ∧
      0 ≤ L ∧ L ≤ δ := by
  intro G P D V s a δ R L
  let H := puncturedCompMap f M A m p₀
  let E := puncturedCompositeDomain f M A m
  letI : Nonempty (puncturedOpens ((M 0).markImage A)) := ⟨p₀⟩
  letI : Nonempty (puncturedOpens ((M m).markImage A)) := ⟨pₘ⟩
  obtain ⟨hbD, haE, hai, hEq, ha⟩ :=
    puncturedCompMap_intermediate_inverse_sheet hf hs hA hc p₀ pₘ hb hbV hproj hei
  obtain ⟨hS, hNorm, hΦ, hδ⟩ := intermediate_marked_angular_defect_le hf hs hA hc p₀ pₘ hq hr hrf
  have hMeas : MeasurableSet (a '' W) :=
    (quadAreaMeasure_image_eq_lintegral_pbQD hS hU ha hai hW hWU).1
  have hBD : b '' W ⊆ G ⁻¹' (a '' W) ∩ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem a hz, hbD (hWU hz)⟩
  refine ⟨intermediate_marked_region_area_le_angular_defect hf hs hA hc p₀ pₘ hq hr hrf hMeas hBD, ?_⟩
  have hc₂ : IsPullbackChain f M m := fun j hj => hc j (by omega)
  have hE : IsOpen E := (isOpen_compDomain hf A.finite_toSet.isClosed M m).preimage continuous_subtype_val
  have hH y (hy : y ∈ E) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₂ p₀ hy).1.self_of_nhds
  have hSf : quadDiffNorm s ≠ ⊤ := (hNorm.trans_lt hrf.lt_top).ne
  obtain ⟨hL₀, hL₁⟩ := inverse_sheet_angular_defect_le_total hq hS hSf hE hH hU hW hWU
    ha he haE hai hEq hΦ
  exact ⟨hL₀, hL₁.trans hδ⟩

end Thurston