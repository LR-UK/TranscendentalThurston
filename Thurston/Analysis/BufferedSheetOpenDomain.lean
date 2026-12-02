module

public import Thurston.Levy.PuncturedDifferentialExtension
public import Thurston.Analysis.HolomorphicDifferentialTransport

@[expose] public section

/-! # Buffered sheets and their differential areas in the open covering domain -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The same chart has the same coefficients and area in the open
domain with the restricted differential. -/
theorem buffered_sheet_restriction_coefficients_and_area
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {D : TopologicalSpace.Opens X} [Nonempty D] [MeasurableSpace D] [BorelSpace D]
    {U : Set ℂ} (hU : IsOpen U) (a : ℂ → D) (b : ℂ → X)
    (ha : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a z)
    (hai : InjOn a U) (he : EqOn ((Subtype.val : D → X) ∘ a) b U)
    (hb : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) (hi : InjOn b U)
    (q : X → ℂ → ℂ) (hq : IsHolQuadDiff q) :
    let R := liftQDHol q (Subtype.val : D → X)
    (∀ z ∈ U, pbQD R a z z = pbQD q b z z) ∧
      ∀ W : Set ℂ, MeasurableSet W → W ⊆ U →
        quadAreaMeasure R (a '' W) = quadAreaMeasure q (b '' W) := by
  let v : D → X := Subtype.val
  let R := liftQDHol q v
  have hv (x : D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hR := isHolQuadDiff_liftQDHol hq hv
  have hc (z : ℂ) (hz : z ∈ U) : pbQD R a z z = pbQD q b z z := by
    have h : v ∘ a =ᶠ[𝓝 z] b :=
      (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).mono fun w hw => he hw
    exact (pbQD_diagonal_liftQDHol hq hv (ha z hz)).trans (pbQD_diagonal_congr_of_eventuallyEq h)
  refine ⟨hc, fun W hW hWU => ?_⟩
  have hA := (quadAreaMeasure_image_eq_lintegral_pbQD hR hU ha hai hW hWU).2
  have hB := (quadAreaMeasure_image_eq_lintegral_pbQD hq hU hb hi hW hWU).2
  rw [hA, hB]
  exact setLIntegral_congr_fun hW fun z hz =>
    congrArg (fun w : ℂ => ENNReal.ofReal ‖w‖) (hc z (hWU hz))

/-- A holomorphic sheet in an open covering domain is a holomorphic
parametrization valued in that domain. Its coefficient and the area
of each measurable chart piece are preserved under restriction. -/
theorem exists_buffered_sheet_in_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (D : TopologicalSpace.Opens X) (d : D)
    [MeasurableSpace D] [BorelSpace D] {U : Set ℂ} (hU : IsOpen U)
    (b : ℂ → X) (hB : MapsTo b U D)
    (hb : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) (hi : InjOn b U) :
    letI : Nonempty D := ⟨d⟩
    ∃ a : ℂ → D, (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a z) ∧
      InjOn a U ∧ EqOn ((Subtype.val : D → X) ∘ a) b U ∧
      ∀ (q : X → ℂ → ℂ), IsHolQuadDiff q →
        let R := liftQDHol q (Subtype.val : D → X)
        (∀ z ∈ U, pbQD R a z z = pbQD q b z z) ∧
        ∀ W : Set ℂ, MeasurableSet W → W ⊆ U →
          quadAreaMeasure R (a '' W) = quadAreaMeasure q (b '' W) := by
  let v : D → X := Subtype.val
  let a := openInclusionInverse D d ∘ b
  have ha : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a z := fun z hz =>
    (openInclusionInverse_holomorphic d (hB hz)).comp z (hb z hz)
  have he : EqOn (v ∘ a) b U := fun _ hz => openInclusionInverse_val d (hB hz)
  have hai : InjOn a U := fun x hx y hy h =>
    hi hx hy ((he hx).symm.trans ((congrArg v h).trans (he hy)))
  let : Nonempty D := ⟨d⟩
  exact ⟨a, ha, hai, he, fun q hq =>
    buffered_sheet_restriction_coefficients_and_area hU a b ha hai he hb hi q hq⟩

end Thurston
