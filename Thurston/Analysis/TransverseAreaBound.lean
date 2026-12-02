module

public import Thurston.Analysis.QCChartPartition
public import Thurston.Analysis.TransverseDensityTarget

@[expose] public section

/-! # The transverse pullback density is dominated by transported area -/

open Set Filter MeasureTheory Complex LiZhongQC
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace Thurston

/-- The operator norm of the real derivative, squared, is bounded by
the quasiconformal constant times the planar Jacobian. -/
theorem norm_sq_fderiv_le_mul_jacobian_of_isKQC {g : ℂ → ℂ} {V : Set ℂ} {K : ℝ}
    (hg : IsKQC g V K) {z : ℂ} (hz : z ∈ V) (hd : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ K * jacobian g z := by
  have h0 : 0 ≤ ‖dz g z‖ + ‖dzbar g z‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hn : ‖fderiv ℝ g z‖ ≤ ‖dz g z‖ + ‖dzbar g z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
    rw [fderiv_eq_dz_dzbar hd]
    calc ‖dz g z * v + dzbar g z * conj v‖ ≤ ‖dz g z * v‖ + ‖dzbar g z * conj v‖ :=
          norm_add_le _ _
      _ = (‖dz g z‖ + ‖dzbar g z‖) * ‖v‖ := by rw [norm_mul, norm_mul, norm_conj, add_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  have h := ac_t_dilatation_of_differentiableAt hg hz hd
  unfold jacobian
  nlinarith

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The square of the transverse coefficient is dominated by the Jacobian
transport of the absolute quadratic coefficient, with the QC factor. -/
theorem transversePullbackDensity_sq_le_qcJacobian
    {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (x : X) (y : Y) {z : ℂ}
    (hz : z ∈ MS.pairDomain h x y) (hd : DifferentiableAt ℝ (MS.pairExpr h x y) z) :
    transversePullbackDensity q h x z ^ 2 ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (jacobian (MS.pairExpr h x y) z) *
        ENNReal.ofReal ‖q y (MS.pairExpr h x y z)‖) := by
  let g := MS.pairExpr h x y
  have hg : IsKQC g (MS.pairDomain h x y) K :=
    (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 x y
  have hqg : transversePullbackDensity q h x z =
      ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (g z)) (fderiv ℝ g z))) :=
    transversePullbackDensity_in_target_chart hq h.continuous x y hz.1 hz.2
  rw [hqg, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (pulledTransverseDensitySq_nonneg _ _)]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (q y (g z)) (by decide : 0 < (2 : ℕ))
  calc
    ENNReal.ofReal (pulledTransverseDensitySq (q y (g z)) (fderiv ℝ g z))
        ≤ ENNReal.ofReal (‖q y (g z)‖ * ‖fderiv ℝ g z‖ ^ 2) := by
          rw [← ha]
          exact ENNReal.ofReal_le_ofReal (pulledTransverseDensitySq_le a _)
    _ ≤ ENNReal.ofReal (‖q y (g z)‖ * (K * jacobian g z)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (norm_sq_fderiv_le_mul_jacobian_of_isKQC hg hz hd) (norm_nonneg _))
    _ = ENNReal.ofReal K * (ENNReal.ofReal (jacobian g z) * ENNReal.ofReal ‖q y (g z)‖) := by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (zero_le_one.trans hg.2.1)]
      ac_rfl

variable [SecondCountableTopology X] [Nonempty X]

/-- The actual global area of the pulled transverse covector is at most the
quasiconformal factor times the total area of the target differential. -/
theorem densityArea_transversePullback_le
    {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    densityArea (transversePullbackDensity q h) ≤ ENNReal.ofReal K * quadDiffNorm q := by
  obtain ⟨x, P, hP, hQ, hdom⟩ := exists_qc_chartPartitions hh
  have hnorm : quadDiffNorm q =
      ∑' i, ∫⁻ z in chartAt ℂ (h (x i)) '' (h '' P i), ENNReal.ofReal ‖q (h (x i)) z‖ := by
    rw [quadDiffNorm, s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hQ]
    simp only [one_mul, Function.comp_apply]
  rw [densityArea_eq_tsum (isDensityFamily_transversePullbackDensity hq h.continuous) hP,
    hnorm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [lintegral_qc_chartPiece_image hh (hP.1 i).1 (hP.1 i).2 (hdom i),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  apply lintegral_mono_ae
  have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 (x i) (h (x i))
  have hd := ae_mono (Measure.restrict_mono (hdom i) le_rfl) (thm9_3_differentiable_ae hqc)
  filter_upwards [hd, ae_restrict_mem (hP.1 i).2] with z hz hzP
  exact transversePullbackDensity_sq_le_qcJacobian hh hq _ _ (hdom i hzP) hz

end Thurston
