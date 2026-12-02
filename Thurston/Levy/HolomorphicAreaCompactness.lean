module

public import TauCeti.Analysis.Complex.Conformal.Montel.Basic
public import Thurston.Analysis.BranchCancellation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Holomorphic limits of finite-area quadratic coefficients on compact pieces -/

open Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace Thurston

/-- A common area bound gives a locally bounded sequence by the circle
mean-value inequality with a uniform interior radius on each compact set. -/
theorem isLocallyBoundedOn_of_holomorphic_area_bound {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    {C : ℝ≥0∞} (hCf : C ≠ ⊤) (hC : ∀ n, ∫⁻ z in U, ‖F n z‖ₑ ≤ C) :
    TauCeti.IsLocallyBoundedOn F U := by
  apply TauCeti.isLocallyBoundedOn_def.2
  intro K hKU hK
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let B := (Real.pi * r ^ 2)⁻¹
  refine ⟨B * C.toReal, fun n z hz => ?_⟩
  have hzU : closedBall z r ⊆ U := (closedBall_subset_cthickening hz r).trans hsub
  have hFm : AEStronglyMeasurable (F n) (volume.restrict U) :=
    (hF n).continuousOn.aestronglyMeasurable hU.measurableSet
  have hFi : Integrable (F n) (volume.restrict U) :=
    ⟨hFm, hasFiniteIntegral_iff_eNorm.2 ((hC n).trans_lt hCf.lt_top)⟩
  have hV : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    exact mul_comm _ _
  have hmean := norm_le_setAverage_norm_ball hr
    (fun w hw => (hF n).analyticOnNhd hU w (hzU hw))
  rw [setAverage_eq, smul_eq_mul, hV] at hmean
  refine hmean.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc (∫ w in ball z r, ‖F n w‖) ≤ ∫ w in U, ‖F n w‖ :=
        setIntegral_mono_set hFi.norm (Eventually.of_forall fun w => norm_nonneg (F n w))
          (Eventually.of_forall fun _ hw => hzU (ball_subset_closedBall hw))
    _ = (∫⁻ w in U, ‖F n w‖ₑ).toReal := integral_norm_eq_lintegral_eNorm hFm
    _ ≤ C.toReal := ENNReal.toReal_mono hCf (hC n)

/-- Montel selection preserves the common area bound, and the area on each
compact part converges to the area of the holomorphic limit. -/
theorem exists_locallyUniform_subseq_holomorphic_area {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    {C : ℝ≥0∞} (hCf : C ≠ ⊤) (hC : ∀ n, ∫⁻ z in U, ‖F n z‖ₑ ≤ C) :
    ∃ (σ : ℕ → ℕ) (Q : ℂ → ℂ), StrictMono σ ∧ DifferentiableOn ℂ Q U ∧
      TendstoLocallyUniformlyOn (fun n => F (σ n)) Q atTop U ∧
      (∫⁻ z in U, ‖Q z‖ₑ) ≤ C ∧
      ∀ K ⊆ U, IsCompact K →
        Tendsto (fun n => ∫ z in K, ‖F (σ n) z‖) atTop (𝓝 (∫ z in K, ‖Q z‖)) := by
  have hB := isLocallyBoundedOn_of_holomorphic_area_bound hU hF hCf hC
  obtain ⟨σ, Q, hσ, hQ, hconv⟩ := TauCeti.montel hU hF hB
  refine ⟨σ, Q, hσ, hQ, hconv, ?_, ?_⟩
  · have hMeas n : AEMeasurable (fun z => ‖F (σ n) z‖ₑ) (volume.restrict U) :=
      ((hF (σ n)).continuousOn.aestronglyMeasurable hU.measurableSet).eNorm
    have hfatou := lintegral_liminf_le' (u := (atTop : Filter ℕ)) hMeas
    calc (∫⁻ z in U, ‖Q z‖ₑ) =
        ∫⁻ z in U, liminf (fun n => ‖F (σ n) z‖ₑ) atTop := by
          apply setLIntegral_congr_fun hU.measurableSet
          intro z hz
          exact (((continuous_eNorm.tendsto _).comp (hconv.tendsto_at hz)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ z in U, ‖F (σ n) z‖ₑ) atTop := hfatou
      _ ≤ C := liminf_le_of_frequently_le' (Eventually.of_forall fun n => hC (σ n)).frequently
  · intro K hKU hK
    let μ := volume.restrict K
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    letI : IsFiniteMeasure μ := ⟨by
      change volume.restrict K univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    obtain ⟨A, hA⟩ := TauCeti.isLocallyBoundedOn_def.1 hB K hKU hK
    exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => A)
      (fun n => ((hF (σ n)).continuousOn.mono hKU).aestronglyMeasurable hKm |>.norm)
      (integrable_const _) (fun n => (ae_restrict_mem hKm).mono fun z hz => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hA (σ n) z hz)
      ((ae_restrict_mem hKm).mono fun z hz => (continuous_norm.tendsto _).comp (hconv.tendsto_at (hKU hz)))

end Thurston
