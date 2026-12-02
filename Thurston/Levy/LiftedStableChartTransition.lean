module

public import Thurston.Analysis.ParametrisedPullbackComposition

@[expose] public section

/-! # Stable complex chart transitions lift without changing their germ -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- Once the closed-lift test identifies the sheets at the overlap
point, local injectivity identifies their germs. The holomorphic
chart change on the base is also the change of coordinates on the
two lifted charts. -/
theorem lifted_stable_chart_coefficient_change
    {X Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {b c : ℂ → Y} {τ : ℂ → ℂ} {z : ℂ}
    (hτ : DifferentiableAt ℂ τ z)
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (τ z))
    (hc : ContinuousAt c z)
    (hSame : c z = b (τ z))
    (hproj : G ∘ c =ᶠ[𝓝 z] G ∘ b ∘ τ)
    (hInj : ∃ V ∈ 𝓝 (c z), InjOn G V) :
    pbQD q c z z = pbQD q b (τ z) (τ z) * deriv τ z ^ 2 := by
  obtain ⟨V, hV, hi⟩ := hInj
  have hbτ : ContinuousAt (b ∘ τ) z := hb.continuousAt.comp hτ.continuousAt
  have hMem : ∀ᶠ w in 𝓝 z, c w ∈ V := hc.eventually hV
  have hMem' : ∀ᶠ w in 𝓝 z, (b ∘ τ) w ∈ V := hbτ.eventually (show V ∈ 𝓝 ((b ∘ τ) z) by change V ∈ 𝓝 (b (τ z)); rwa [← hSame])
  have hEq : c =ᶠ[𝓝 z] b ∘ τ := by
    filter_upwards [hMem, hMem', hproj] with w h₁ h₂ h
    exact hi h₁ h₂ h
  rw [pbQD_diagonal_congr_of_eventuallyEq hEq]
  exact pbQD_diagonal_comp_complex hq hτ hb

end Thurston