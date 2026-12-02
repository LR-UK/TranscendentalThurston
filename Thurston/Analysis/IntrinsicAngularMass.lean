module

public import Thurston.Analysis.AngularWeightTransport
public import Thurston.Analysis.BranchProjectionMeasure
public import Thurston.Analysis.MatchedAngularIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! # The angular and exterior defect as intrinsic source area loss -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- A compatible chart partition computes an ordinary real integral on the
disjoint union by summing the integrals on its planar pieces. -/
theorem integral_chartPartitionMeasure (x : ℕ → X) (P : ℕ → Set X)
    {D : ℕ × ℂ → ℝ} (hDm : Measurable D) (hD : Integrable D (chartPartitionMeasure x P)) :
    (∫ p, D p ∂chartPartitionMeasure x P) = ∑' i, ∫ z in chartAt ℂ (x i) '' P i, D (i, z) := by
  rw [chartPartitionMeasure, integral_sum_measure hD]
  refine tsum_congr fun i => ?_
  have hi : Measurable (Prod.mk i : ℂ → ℕ × ℂ) := measurable_const.prodMk measurable_id
  exact integral_map hi.aemeasurable hDm.aestronglyMeasurable

/-- Integrating the actual angular and exterior coefficients in the relative
charts gives the total area minus the signed projection on the regular
domain. Thus the exterior is already included in the same defect. -/
theorem integral_liftedAngularMass_eq_intrinsic {q : Z → ℂ → ℂ}
    {G : Y → Z} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G v)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)))
    (D : ℕ × ℂ → ℝ) (hDm : Measurable D)
    (hDeq : ∀ i, ∀ z ∈ chartAt ℂ (x i) '' P i,
      let g := MS.pairExpr h (x i) (h (x i))
      let U := MS.pairDomain h (x i) (h (x i)) ∩
        g ⁻¹' ((chartAt ℂ (h (x i))).target ∩ (chartAt ℂ (h (x i))).symm ⁻¹' V)
      D (i, z) = U.indicator (fun w => jacobian g w * (‖r (h (x i)) (g w)‖ -
        quadraticProjection (liftQD q G (h (x i)) (g w)) (r (h (x i)) (g w)))) z +
        Uᶜ.indicator (fun w => (transportedQuadraticArea r h (x i) (h (x i)) w).toReal) z)
    (hm : Measurable (liftedQuadraticPhase q r G V)) :
    (∫ p, D p ∂chartPartitionMeasure x P) =
      (quadDiffNorm r).toReal - ∫ v in V, liftedQuadraticPhase q r G V v ∂quadAreaMeasure r := by
  classical
  let Φ := liftedQuadraticPhase q r G V
  let F (v : Y) := 1 - Φ v
  let μ := chartPartitionMeasure x P
  let A (p : ℕ × ℂ) := (transportedQuadraticArea r h (x p.1) (h (x p.1)) p.2).toReal
  let W (i : ℕ) := chartAt ℂ (x i) '' P i
  let y (i : ℕ) := h (x i)
  let g (i : ℕ) := MS.pairExpr h (x i) (y i)
  let e (i : ℕ) := chartAt ℂ (y i)
  let E (i : ℕ) := (e i).target.piecewise (e i).symm (fun _ => y i)
  let B (i : ℕ) (w : ℂ) := ‖r (y i) w‖ * F (E i w)
  have hFm : Measurable F := measurable_const.sub hm
  have hΦb (v : Y) : |Φ v| ≤ 1 := by
    by_cases hv : v ∈ V
    · change |liftedQuadraticPhase q r G V v| ≤ 1
      rw [liftedQuadraticPhase, indicator_of_mem hv]
      exact abs_quadraticPhase_le_one _ _
    · simp [Φ, liftedQuadraticPhase, hv]
  have hF₀ (v : Y) : 0 ≤ F v := sub_nonneg.2 ((le_abs_self _).trans (hΦb v))
  have hF₂ (v : Y) : F v ≤ 2 := by
    dsimp only [F]
    linarith [neg_le_of_abs_le (hΦb v)]
  have hEm i : Measurable (E i) :=
    (e i).continuousOn_symm.measurable_piecewise continuousOn_const (e i).open_target.measurableSet
  have hBm i : Measurable (B i) :=
    (measurable_coeff_of_isHolQuadDiff hr (y i)).norm.mul (hFm.comp (hEm i))
  have hB₀ i w : 0 ≤ B i w := mul_nonneg (norm_nonneg _) (hF₀ _)
  have hB₂ i w : B i w ≤ 2 * ‖r (y i) w‖ := by
    change ‖r (y i) w‖ * F (E i w) ≤ _
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hF₂ _) (norm_nonneg _)
  obtain ⟨hAm, hAi, -, -⟩ := transportedQuadraticArea_chartPartition hr hrf hh hP hQ hdom
  have hqc i : IsKQC (g i) (MS.pairDomain h (x i) (y i)) K :=
    (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 _ _
  have hAE i : ∀ᵐ z ∂volume.restrict (W i), 0 ≤ jacobian (g i) z := by
    have hj : ∀ᵐ z ∂volume.restrict (W i), 0 < jacobian (g i) z :=
      ae_mono (Measure.restrict_mono (hdom i) le_rfl) (thm9_6_cor2_jacobian_pos (hqc i))
    exact hj.mono fun _ hz => hz.le
  have hAg i z (hz : z ∈ W i) (hj : 0 ≤ jacobian (g i) z) :
      A (i, z) = jacobian (g i) z * ‖r (y i) (g i z)‖ := by
    dsimp only [A]
    rw [transportedQuadraticArea, indicator_of_mem (hdom i hz),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hj, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hDg i z (hz : z ∈ W i) (hj : 0 ≤ jacobian (g i) z) :
      D (i, z) = jacobian (g i) z * B i (g i z) := by
    let w := g i z
    let v := (e i).symm w
    let U := MS.pairDomain h (x i) (y i) ∩ (g i) ⁻¹' ((e i).target ∩ (e i).symm ⁻¹' V)
    have hsrc : h ((chartAt ℂ (x i)).symm z) ∈ (e i).source := (hdom i hz).2
    have hwt : w ∈ (e i).target := (e i).map_source hsrc
    have hEw : E i w = v := piecewise_eq_of_mem _ _ _ hwt
    have hv : v ∈ (e i).source := (e i).map_target hwt
    have hvw : e i v = w := (e i).right_inv hwt
    have he : z ∈ U ↔ v ∈ V :=
      ⟨fun hu => hu.2.2, fun hv' => ⟨hdom i hz, hwt, hv'⟩⟩
    have hh' := hDeq i z hz
    change D (i, z) = U.indicator _ z + Uᶜ.indicator _ z at hh'
    rw [hh']
    change _ = jacobian (g i) z * (‖r (y i) w‖ * (1 - Φ (E i w)))
    rw [hEw]
    by_cases hv' : v ∈ V
    · have hzU := he.2 hv'
      have hp : Φ v = quadraticPhase (liftQD q G (y i) w) (r (y i) w) := by
        rw [show Φ v = quadraticPhase (liftQD q G (y i) (e i v)) (r (y i) (e i v)) from
          liftedQuadraticPhase_in_chart hr (y i) hv' hv (hG v hv'), hvw]
      rw [indicator_of_mem hzU, indicator_of_notMem (show z ∉ Uᶜ from fun hn => hn hzU),
        add_zero, hp, norm_mul_one_sub_quadraticPhase]
    · have hzU : z ∉ U := fun hz' => hv' (he.1 hz')
      have hzero : Φ v = 0 := indicator_of_notMem hv' _
      rw [indicator_of_notMem hzU, indicator_of_mem (show z ∈ Uᶜ from hzU), zero_add, hzero, sub_zero,
        mul_one]
      exact hAg i z hz hj
  have hDint : Integrable D μ := by
    apply (hAi.const_mul 2).mono' hDm.aestronglyMeasurable
    have hbound : ∀ᵐ p ∂μ, |D p| ≤ 2 * A p := by
      apply ae_chartPartitionMeasure_of_ae_pieces x P
      · exact measurableSet_le hDm.abs (measurable_const.mul hAm)
      · intro i
        filter_upwards [hAE i, ae_restrict_mem (hP.1 i).2] with z hz hzW
        rw [hDg i z hzW hz, abs_of_nonneg (mul_nonneg hz (hB₀ i _)), hAg i z hzW hz]
        calc jacobian (g i) z * B i (g i z)
          _ ≤ jacobian (g i) z * (2 * ‖r (y i) (g i z)‖) :=
            mul_le_mul_of_nonneg_left (hB₂ i _) hz
          _ = 2 * (jacobian (g i) z * ‖r (y i) (g i z)‖) := by ring
    simpa only [Real.norm_eq_abs] using hbound
  have hei i : (∫ z in W i, D (i, z)) = ∫ v in h '' P i, F v ∂quadAreaMeasure r := by
    have hs : MeasurableSet (h '' P i) :=
      measurableSet_of_measurable_chartImage (y i) (hQ.1 i).1 (hQ.1 i).2
    rw [setIntegral_quadAreaMeasure_eq_in_chart hr (y i) hs (hQ.1 i).1 hFm,
      chart_image_homeomorph_eq_pairExpr_image h (x i) (y i) (hP.1 i).1]
    calc
      _ = ∫ z in W i, jacobian (g i) z * B i (g i z) := by
        apply integral_congr_ae
        filter_upwards [hAE i, ae_restrict_mem (hP.1 i).2] with z hj hz
        exact hDg i z hz hj
      _ = ∫ w in g i '' W i, B i w :=
        (setIntegral_image_eq_integral_qc_jacobian_nonneg (hqc i) (hP.1 i).2 (hdom i)
          (hBm i) (hB₀ i)).symm
      _ = _ := by
        apply setIntegral_congr_fun (by
          rw [← chart_image_homeomorph_eq_pairExpr_image h (x i) (y i) (hP.1 i).1]
          exact (hQ.1 i).2)
        rintro w ⟨z, hz, rfl⟩
        have hj : g i z ∈ (e i).target := (e i).map_source (hdom i hz).2
        have hj' : E i (g i z) = (e i).symm (g i z) := piecewise_eq_of_mem _ _ _ hj
        change ‖r (y i) (g i z)‖ * F (E i (g i z)) = _
        rw [hj']
  letI : IsFiniteMeasure (quadAreaMeasure r) := ⟨by rw [quadAreaMeasure_univ hr]; exact hrf.lt_top⟩
  have hΦi : Integrable Φ (quadAreaMeasure r) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => by
      simpa only [Real.norm_eq_abs] using hΦb v)
  have hFi : Integrable F (quadAreaMeasure r) := (integrable_const (1 : ℝ)).sub hΦi
  have hparts : (∑' i, ∫ v in h '' P i, F v ∂quadAreaMeasure r) = ∫ v, F v ∂quadAreaMeasure r := by
    rw [← integral_iUnion (fun i => measurableSet_of_measurable_chartImage (y i)
      (hQ.1 i).1 (hQ.1 i).2) hQ.2.1 hFi.integrableOn, hQ.2.2, Measure.restrict_univ]
  rw [integral_chartPartitionMeasure x P hDm hDint]
  change (∑' i, ∫ z in W i, D (i, z)) = _
  simp only [hei, hparts]
  change (∫ v, (1 : ℝ) - Φ v ∂quadAreaMeasure r) = _
  rw [integral_sub (integrable_const _) hΦi, integral_const, smul_eq_mul, mul_one]
  change ((quadAreaMeasure r) univ).toReal - (∫ v, Φ v ∂quadAreaMeasure r) = _
  rw [quadAreaMeasure_univ hr]
  congr 1
  rw [← integral_indicator hV.measurableSet]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  by_cases hv : v ∈ V
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv]
    exact indicator_of_notMem hv _

end Thurston
