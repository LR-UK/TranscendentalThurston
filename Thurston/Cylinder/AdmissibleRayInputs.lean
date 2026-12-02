module

public import Thurston.Cylinder.OddPuncture
public import LiZhongQC.Lemmas.FiniteTypeComparison

@[expose] public section

/-! # Analytic inputs of the cylinder asymptotic on an admissible ray -/

open LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]

/-- An initial differential of an admissible positive-distance marking has finite area
and its vertical critical set is null. It suffices to apply the marking at one positive
time on the ray. -/
theorem cylinder_asymptotic_analytic_inputs {g n : ℕ} (hg : g ≠ 0 ∨ n ≠ 0)
    (hex : ¬ IsExceptionalType g n 0)
    (X₀ : FiniteTypeStructure X g n 0) (Y : FiniteTypeRS.{u} g n 0)
    {h : X ≃ₜ Y.carrier} {q : X → ℂ → ℂ} {q' : Y.carrier → ℂ → ℂ}
    {k : ℝ} (hk : 0 < k) (hray : IsAdmissibleTeichmullerMap X₀ h q q' k) :
    IsHolQuadDiff q ∧ q ≠ 0 ∧ quadDiffNorm q ≠ ⊤ ∧ IsAreaNull (s26v_E (-q)) := by
  refine ⟨hray.2.initial, hray.2.initial_ne, ?_, ?_⟩
  · exact (s82cmp_core_all hex X₀ Y h hray.2.qc hray hk
      (ContinuousMap.Homotopic.refl _)).1.ne
  · exact isAreaNull_s26v_E_neg_of_admissible' hg X₀ Y.structure' hray

end Thurston

