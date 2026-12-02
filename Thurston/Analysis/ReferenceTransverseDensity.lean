module

public import Thurston.Analysis.TransverseAdmissibility

@[expose] public section

/-! # The transverse density of the identity is the flat reference density -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- In the same source and target chart, the identity pulls back the transverse
covector with norm exactly the square root of the flat area coefficient. -/
theorem transversePullbackDensity_id {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    transversePullbackDensity q id x z = ENNReal.ofReal (Real.sqrt ‖q x z‖) := by
  let g := fun w => chartAt ℂ x ((chartAt ℂ x).symm w)
  have he : g =ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with w hw
    exact (chartAt ℂ x).right_inv hw
  have hg : fderiv ℝ g z = ContinuousLinearMap.mul ℝ ℂ 1 := by
    rw [he.fderiv_eq, fderiv_id]
    ext w
    simp
  have h := transversePullbackDensity_in_target_chart hq continuous_id x x hz
    ((chartAt ℂ x).map_target hz)
  change transversePullbackDensity q id x z =
    ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q x (g z)) (fderiv ℝ g z))) at h
  rw [h, hg, he.self_of_nhds, id_eq]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (q x z) (by decide : 0 < (2 : ℕ))
  rw [← ha, pulledTransverseDensitySq_conformal, norm_one, one_pow, mul_one]

/-- The reference conformal density has exactly the area of the quadratic
differential, including zero or infinite area. -/
theorem densityArea_transversePullback_id {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P) :
    densityArea (transversePullbackDensity q id) = quadDiffNorm q := by
  rw [densityArea_eq_tsum (isDensityFamily_transversePullbackDensity hq continuous_id) hP,
    quadDiffNorm, s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hP]
  refine tsum_congr fun i => ?_
  simp only [one_mul]
  apply setLIntegral_congr_fun (hP.1 i).2
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hz
  dsimp only
  rw [transversePullbackDensity_id hq _ ((chartAt ℂ (x i)).map_source ((hP.1 i).1 hy)),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

/-- Its finite coefficients can be converted to the real L² model everywhere. -/
theorem transversePullbackDensity_ne_top (q : X → ℂ → ℂ)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (h : Y → X) (y : Y) (z : ℂ) :
    transversePullbackDensity q h y z ≠ ⊤ := by
  by_cases hz : z ∈ (chartAt ℂ y).target
  · simp only [transversePullbackDensity, indicator_of_mem hz]
    exact ENNReal.ofReal_lt_top.ne
  · simp [transversePullbackDensity, hz]

end Thurston
