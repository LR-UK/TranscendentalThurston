module

public import Thurston.Analysis.PushforwardProjection

@[expose] public section

/-! # The angular loss decreases at intermediate pushforward levels -/

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  [SecondCountableTopology Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The signed projections have the same integral whenever their
full pushforwards agree. Decreasing the source norm then decreases
the corresponding angular loss. -/
theorem angular_defect_le_of_eq_pushforward
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {s : Z → ℂ → ℂ} (hs : IsHolQuadDiff s) (hsf : quadDiffNorm s ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V) (hCovG : IsCoveringMap (fun y : V => G y))
    (hG : ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G v)
    {H : Z → X} {W : Set Z} (hW : IsOpen W) (hCovH : IsCoveringMap (fun z : W => H z))
    (hH : ∀ w ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H w)
    (hΦG : Measurable (liftedQuadraticPhase q r G V))
    (hΦH : Measurable (liftedQuadraticPhase q s H W))
    (hEq : pushforwardQD r G V = pushforwardQD s H W)
    (hNorm : quadDiffNorm s ≤ quadDiffNorm r) :
    (quadDiffNorm s).toReal - (∫ z in W, liftedQuadraticPhase q s H W z ∂quadAreaMeasure s) ≤
      (quadDiffNorm r).toReal - (∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r) := by
  obtain ⟨x, P, R, hP, hR, hD, hPU⟩ := exists_buffered_projection_partition (X := X)
  have hUpper := pushforward_projection_eq_of_buffered_partition hq hr hrf hV hCovG hG hΦG x P R hP hR hD hPU
  have hLower := pushforward_projection_eq_of_buffered_partition hq hs hsf hW hCovH hH hΦH x P R hP hR hD hPU
  rw [hEq, hLower] at hUpper
  rw [hUpper]
  exact sub_le_sub_right (ENNReal.toReal_mono hrf hNorm) _

end Thurston