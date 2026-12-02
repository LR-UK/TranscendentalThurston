module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # The divisor contribution to boundary turning from Stokes -/

open Set TauCeti
open scoped Manifold ContDiff BigOperators

namespace Thurston

/-- Apply Stokes to the closed angular form on an oriented surface
with discs excised around the divisor. The orientation of the
excised circles enters with the opposite sign to the original
boundary in the identification of the boundary integral. -/
theorem sum_boundary_windings_eq_divisor_orders_of_stokes
    {M I P : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [Fintype I]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (φ : RoughForm (𝓡∂ 2) M ℝ 1)
    (hSmooth : IsSmoothForm (𝓡∂ 2) 1 φ)
    (hCompact : IsCompact
      (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ))
    (hClosed : TauCeti.mextDeriv φ = 0)
    (winding : I → ℤ) (D : Finset P) (order : P → ℤ)
    (hIntegral : integralTopForm (boundaryOrientation o) (boundaryRestriction φ) =
      ((∑ i, (winding i : ℝ)) - ∑ p ∈ D, (order p : ℝ)) * (2 * Real.pi)) :
    (∑ i, winding i) = ∑ p ∈ D, order p := by
  have hStokes := integralTopForm_mextDeriv (n := 1) o hSmooth hCompact
  rw [hClosed, hIntegral] at hStokes
  have hZero : ((∑ i, (winding i : ℝ)) - ∑ p ∈ D, (order p : ℝ)) * (2 * Real.pi) = 0 := by
    rw [← hStokes]
    simp
  have hReal := sub_eq_zero.1 ((mul_eq_zero.1 hZero).resolve_right (by positivity : 2 * Real.pi ≠ 0))
  exact_mod_cast hReal

local instance instPositivePeriodTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The angular form is the pullback of \(dt\) from the circle of
period \(2\pi\). Smoothness and closedness follow from this description. -/
theorem sum_boundary_windings_eq_divisor_orders_of_smooth_phase
    {M I P : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype I]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (phase : M → AddCircle (2 * Real.pi)) (hPhase : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ phase)
    (winding : I → ℤ) (D : Finset P) (order : P → ℤ) :
    let φ := SmoothForm.mpullback phase hPhase (AddCircle.timeForm (2 * Real.pi))
    integralTopForm (boundaryOrientation o) (boundaryRestriction φ.1) =
      ((∑ i, (winding i : ℝ)) - ∑ p ∈ D, (order p : ℝ)) * (2 * Real.pi) →
    (∑ i, winding i) = ∑ p ∈ D, order p := by
  intro φ hIntegral
  have hSmooth : IsSmoothForm (𝓡∂ 2) 1 φ.1 := φ.isSmoothForm.of_le (by simp)
  have hClosed : TauCeti.mextDeriv φ.1 = 0 :=
    (SmoothForm.isClosed_def φ).mp ((AddCircle.isClosed_timeForm (2 * Real.pi)).mpullback phase hPhase)
  exact sum_boundary_windings_eq_divisor_orders_of_stokes o φ.1 hSmooth
    ((_root_.isClosed_tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ.1).isCompact)
    hClosed winding D order hIntegral


end Thurston

