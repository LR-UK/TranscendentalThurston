module

public import Thurston.Analysis.QuadAreaMeasure

@[expose] public section

/-! # Scalar normalization of the intrinsic flat-area measure -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- Multiplying the differential multiplies the positive area measure
by the norm of the scalar, on every measurable region. -/
theorem quadAreaMeasure_smul
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (a : ℂ) :
    quadAreaMeasure (a • q) = ENNReal.ofReal ‖a‖ • quadAreaMeasure q := by
  obtain ⟨x, P, hP, -⟩ := s82cmp_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  have ha : IsHolQuadDiff (a • q) := (holQuadDiffSubmodule _).smul_mem a hq
  ext W hW
  rw [quadAreaMeasure_eq_chartDensityMeasure ha hP, quadAreaMeasure_eq_chartDensityMeasure hq hP,
    smul_apply, smul_eq_mul, chartDensityMeasure_transverse_id_apply ha hP hW,
    chartDensityMeasure_transverse_id_apply hq hP hW, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg a)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Thurston
