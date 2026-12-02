module

public import Thurston.Levy.BufferedSheetLimit
public import Thurston.Levy.AlignedBufferedLimits

@[expose] public section

/-! # Simultaneous nonzero, aligned limits of coefficients on chosen sheets -/

open Set Filter Metric Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section
namespace Thurston

/-- The base chart and every retained projected sheet in a finite
tower admit nonzero limits on the same subsequence. A vanishing
angular loss on each smaller disc makes every sheet's coefficient
a positive multiple of the base limit. -/
theorem exists_common_aligned_limits_of_buffered_tower
    {I : Type*} [Finite I] (base : I)
    {Y : ℕ → I → Type*} [∀ n i, TopologicalSpace (Y n i)] [∀ n i, ChartedSpace ℂ (Y n i)]
    [∀ n i, IsManifold 𝓘(ℂ) ω (Y n i)] [∀ n i, SecondCountableTopology (Y n i)]
    [∀ n i, Nonempty (Y n i)] [∀ n i, MeasurableSpace (Y n i)] [∀ n i, BorelSpace (Y n i)]
    (r : ∀ n i, Y n i → ℂ → ℂ) (hr : ∀ n i, IsHolQuadDiff (r n i))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hNorm : ∀ n i, quadDiffNorm (r n i) ≤ C)
    (b : ∀ n i, ℂ → Y n i) {z₀ : ℂ} {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    (hb : ∀ n i, ∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b n i) z)
    (hbi : ∀ n i, InjOn (b n i) (ball z₀ R₂))
    {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ i, ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (r n i)).real (b n i '' ball z₀ R₁))
    (hLoss : ∀ i, ∀ z : ℂ, ∀ δ > 0, closedBall z δ ⊆ ball z₀ R₂ →
      Tendsto (fun n => ∫ w in ball z δ,
        ‖pbQD (r n i) (b n i) w w‖ -
          quadraticProjection (pbQD (r n base) (b n base) w w) (pbQD (r n i) (b n i) w w))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (Q : I → ℂ → ℂ), StrictMono σ ∧
      (∀ i, DifferentiableOn ℂ (Q i) (ball z₀ R₂) ∧
        TendstoLocallyUniformlyOn (fun n z => pbQD (r (σ n) i) (b (σ n) i) z z) (Q i) atTop (ball z₀ R₂) ∧
        (∫⁻ z in ball z₀ R₂, ‖Q i z‖ₑ) ≤ C ∧ ∃ z ∈ closedBall z₀ R₁, Q i z ≠ 0) ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ z ∈ ball z₀ R₂, Q i z = c * Q base z := by
  let U := ball z₀ R₂
  let K := closedBall z₀ R₁
  let F (n : ℕ) (i : I) (z : ℂ) := pbQD (r n i) (b n i) z z
  have hU : IsOpen U := isOpen_ball
  have hKU : K ⊆ U := closedBall_subset_ball hR
  have hK : IsCompact K := isCompact_closedBall _ _
  have hD (n : ℕ) (i : I) : DifferentiableOn ℂ (F n i) U :=
    differentiableOn_pbQD_diagonal (hr n i) hU (hb n i)
  have hFin (n : ℕ) (i : I) : IsFiniteMeasure (quadAreaMeasure (r n i)) := ⟨by
    rw [quadAreaMeasure_univ (hr n i)]
    exact (hNorm n i).trans_lt hC.lt_top⟩
  have hArea (n : ℕ) (i : I) :
      (∫⁻ z in U, ‖F n i z‖ₑ) ≤ C := by
    have h := (quadAreaMeasure_image_eq_lintegral_pbQD (hr n i) hU (hb n i) (hbi n i)
      hU.measurableSet subset_rfl).2
    simp only [ofReal_norm] at h
    change quadAreaMeasure (r n i) (b n i '' U) = _ at h
    rw [← h]
    exact (measure_mono (subset_univ _)).trans ((quadAreaMeasure_univ (hr n i)).le.trans (hNorm n i))
  obtain ⟨σ, Q, hσ, hLim⟩ := exists_common_subseq_of_eventual_chart_bounds
    (fun _ : I => U) (fun _ => hU) F (fun _ => C) (fun _ => hC)
    (fun i => Eventually.of_forall fun n => ⟨hD n i, hArea n i⟩)
  have hNZ (i : I) : ∃ z ∈ K, Q i z ≠ 0 := by
    apply exists_ne_zero_on_of_compact_area_limit hε _ ((hLim i).2.2.2 K hKU hK)
    filter_upwards [hσ.tendsto_atTop.eventually (hMass i)] with n hn
    let m := σ n
    letI := hFin m i
    have hM : ε ≤ (quadAreaMeasure (r m i)).real (b m i '' K) :=
      hn.trans (measureReal_mono (image_mono ball_subset_closedBall))
    have hA := (quadAreaMeasure_image_eq_lintegral_pbQD (hr m i) hU (hb m i) (hbi m i)
      hK.isClosed.measurableSet hKU).2
    change quadAreaMeasure (r m i) (b m i '' K) = ∫⁻ z in K, ENNReal.ofReal ‖F m i z‖ at hA
    rw [measureReal_def, hA] at hM
    simp only [ofReal_norm] at hM
    rw [integral_norm_eq_lintegral_eNorm (((hD m i).continuousOn.mono hKU).aestronglyMeasurable
      hK.isClosed.measurableSet)]
    exact hM
  refine ⟨σ, Q, hσ, fun i => ⟨(hLim i).1, (hLim i).2.1, (hLim i).2.2.1, hNZ i⟩, fun i => ?_⟩
  apply exists_pos_ratio_of_locally_uniform_sheet_limits hU (convex_ball _ _).isPreconnected
    ((hLim base).1.analyticOnNhd hU) ((hLim i).1.analyticOnNhd hU)
    (let ⟨z, hz, hn⟩ := hNZ base; ⟨z, hKU hz, hn⟩)
    (let ⟨z, hz, hn⟩ := hNZ i; ⟨z, hKU hz, hn⟩)
    (fun n => (hD (σ n) base).continuousOn) (fun n => (hD (σ n) i).continuousOn)
    (hLim base).2.1 (hLim i).2.1
  intro z δ hδ hz
  exact (hLoss i z δ hδ hz).comp hσ.tendsto_atTop

end Thurston