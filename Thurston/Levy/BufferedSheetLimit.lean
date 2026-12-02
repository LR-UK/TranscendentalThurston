module

public import Thurston.Analysis.BranchIntrinsicArea
public import Thurston.Levy.EventualChartLimits

@[expose] public section

/-! # Nonzero limits on a retained inverse sheet -/

open Set Filter Topology Metric MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section

namespace Thurston

/-- Uniform positive area on a middle disc and bounded total area give
a locally uniform coefficient limit on the larger disc. The limit is
nonzero on the closed middle disc. -/
theorem exists_nonzero_limit_of_buffered_sheet_area
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, SecondCountableTopology (Y n)]
    [∀ n, Nonempty (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (r : ∀ n, Y n → ℂ → ℂ) (hr : ∀ n, IsHolQuadDiff (r n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hNorm : ∀ n, quadDiffNorm (r n) ≤ C)
    (b : ∀ n, ℂ → Y n) {z₀ : ℂ} {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    (hb : ∀ᶠ n in atTop, (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b n) z) ∧
      InjOn (b n) (ball z₀ R₂))
    {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (r n)).real (b n '' ball z₀ R₁)) :
    ∃ (σ : ℕ → ℕ) (Q : ℂ → ℂ), StrictMono σ ∧ DifferentiableOn ℂ Q (ball z₀ R₂) ∧
      TendstoLocallyUniformlyOn (fun n z => pbQD (r (σ n)) (b (σ n)) z z) Q atTop (ball z₀ R₂) ∧
      (∫⁻ z in ball z₀ R₂, ‖Q z‖ₑ) ≤ C ∧
      ∃ z ∈ closedBall z₀ R₁, Q z ≠ 0 := by
  let U := ball z₀ R₂
  let K := closedBall z₀ R₁
  let F (n : ℕ) (z : ℂ) := pbQD (r n) (b n) z z
  have hKU : K ⊆ U := closedBall_subset_ball hR
  have hU : IsOpen U := isOpen_ball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hFin (n : ℕ) : IsFiniteMeasure (quadAreaMeasure (r n)) := ⟨by
    rw [quadAreaMeasure_univ (hr n)]
    exact (hNorm n).trans_lt hC.lt_top⟩
  have hBound : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U ∧ (∫⁻ z in U, ‖F n z‖ₑ) ≤ C := by
    filter_upwards [hb] with n hn
    refine ⟨differentiableOn_pbQD_diagonal (hr n) hU hn.1, ?_⟩
    have hArea := (quadAreaMeasure_image_eq_lintegral_pbQD (hr n) hU hn.1 hn.2 hU.measurableSet subset_rfl).2
    simp only [ofReal_norm] at hArea
    change quadAreaMeasure (r n) (b n '' U) = ∫⁻ z in U, ‖F n z‖ₑ at hArea
    rw [← hArea]
    exact (measure_mono (subset_univ _)).trans ((quadAreaMeasure_univ (hr n)).le.trans (hNorm n))
  obtain ⟨σ, Q, hσ, hQ⟩ := exists_common_subseq_of_eventual_chart_bounds
    (fun _ : Unit => U) (fun _ => hU) (fun n _ => F n) (fun _ => C)
      (fun _ => hC) (fun _ => hBound)
  obtain ⟨hQd, hQu, hQc, hQi⟩ := hQ ()
  refine ⟨σ, Q (), hσ, hQd, hQu, hQc, ?_⟩
  apply exists_ne_zero_on_of_compact_area_limit hε _ (hQi K hKU hK)
  filter_upwards [hσ.tendsto_atTop.eventually (hb.and hMass)] with n hn
  let m := σ n
  letI := hFin m
  have hM : ε ≤ (quadAreaMeasure (r m)).real (b m '' K) :=
    hn.2.trans (measureReal_mono (image_mono ball_subset_closedBall))
  have hA := (quadAreaMeasure_image_eq_lintegral_pbQD (hr m) hU hn.1.1 hn.1.2
    hK.isClosed.measurableSet hKU).2
  change quadAreaMeasure (r m) (b m '' K) = ∫⁻ z in K, ENNReal.ofReal ‖F m z‖ at hA
  rw [measureReal_def, hA] at hM
  simp only [ofReal_norm] at hM
  rw [integral_norm_eq_lintegral_eNorm
    (((differentiableOn_pbQD_diagonal (hr m) hU hn.1.1).continuousOn.mono hKU
      ).aestronglyMeasurable hK.isClosed.measurableSet)]
  exact hM

end Thurston

