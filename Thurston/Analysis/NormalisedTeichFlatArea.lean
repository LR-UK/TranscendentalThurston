module

public import Thurston.Analysis.TeichFlatAreaTransport
public import Thurston.Analysis.QuadAreaScalar

@[expose] public section

/-! # The area-preserving normalization of the Teichmüller ray -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Rescaling the terminal differential by the reciprocal dilatation
makes the exact stretch preserve its positive area on all regions. -/
theorem map_quadAreaMeasure_symm_normalised_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k t : ℝ}
    (h : IsTeichmullerMap f q r k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) :
    Measure.map f.symm (quadAreaMeasure ((Real.exp (-(2 * t)) : ℂ) • r)) =
      quadAreaMeasure q := by
  rw [quadAreaMeasure_smul h.terminal, Measure.map_smul _ f.symm.continuous.measurable.aemeasurable,
    map_quadAreaMeasure_symm_teichmuller h, hK, smul_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_smul]

/-- The same normalization preserves total quadratic area. -/
theorem quadDiffNorm_normalised_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k t : ℝ}
    (h : IsTeichmullerMap f q r k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) :
    quadDiffNorm ((Real.exp (-(2 * t)) : ℂ) • r) = quadDiffNorm q := by
  have hr := (holQuadDiffSubmodule Y).smul_mem (Real.exp (-(2 * t)) : ℂ) h.terminal
  have he := congrArg (fun μ : Measure X => μ univ)
    (map_quadAreaMeasure_symm_normalised_teichmuller h hK)
  rwa [Measure.map_apply f.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
    quadAreaMeasure_univ hr, quadAreaMeasure_univ h.initial] at he

end Thurston
