module

public import Thurston.Analysis.SmoothACApproximation
public import Thurston.Analysis.TransverseApproximationEstimate
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Smooth approximants of absolutely continuous transverse paths -/

open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Interval

namespace Thurston

/-- A smooth approximation stays within the chart and its transverse
variation increases by at most the prescribed error. -/
theorem exists_smooth_transverse_approximation_in_chart
    {p : ℝ → ℂ} {q : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hq : ContinuousOn q U)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hp : AbsolutelyContinuousOnInterval p a b) (hP : MapsTo p (Icc a b) U) :
    ∃ Q : ℝ → ℂ, ContDiff ℝ 1 Q ∧ Q a = p a ∧ Q b = p b ∧ MapsTo Q (Icc a b) U ∧
      (∫ t in a..b, transverseSpeed (q (Q t)) (deriv Q t)) ≤
        (∫ t in a..b, transverseSpeed (q (p t)) (deriv p t)) + ε := by
  let C := p '' Icc a b
  have hpc : ContinuousOn p (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hp.continuousOn
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hpc
  obtain ⟨η, hη, hKU⟩ := hC.exists_cthickening_subset_open hU hP.image_subset
  obtain ⟨κ, hκ, hK₀⟩ := hC.exists_isCompact_cthickening
  let r := min η κ
  have hr : 0 < r := lt_min hη hκ
  let K := Metric.cthickening r C
  have hK : IsCompact K :=
    hK₀.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right _ _) _)
  have hK' : K ⊆ U := (Metric.cthickening_mono (min_le_left _ _) _).trans hKU
  have hpK (t : ℝ) (ht : t ∈ Icc a b) : p t ∈ K :=
    Metric.self_subset_cthickening _ ⟨t, ht, rfl⟩
  have hqK : ContinuousOn q K := hq.mono hK'
  have hB : BddAbove ((fun z => Real.sqrt ‖q z‖) '' K) :=
    (hK.image_of_continuousOn ((Real.continuous_sqrt.comp continuous_norm).comp_continuousOn hqK)).bddAbove
  obtain ⟨M, hM⟩ := hB
  let B := max M 0
  have hB₀ : 0 ≤ B := le_max_right _ _
  have hBound (z : ℂ) (hz : z ∈ K) : Real.sqrt ‖q z‖ ≤ B :=
    (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let L := ∫ t in a..b, ‖deriv p t‖
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
  let ℓ := ε / (2 * (L + 1))
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hqK)
    (ℓ ^ 2) (by positivity)
  let s := min (r / 4) (min (δ / 4) (ε / (4 * (B + 1))))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨Q, hQ, hQa, hQb, hUniform, hD⟩ :=
    exists_contDiff_approximation_of_absolutelyContinuous hab hs hp
  have hS₀ : s ≤ r / 4 := min_le_left _ _
  have hS₁ : s ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hS₂ : s ≤ ε / (4 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hQK (t : ℝ) (ht : t ∈ Icc a b) : Q t ∈ K := by
    apply Metric.mem_cthickening_of_dist_le (Q t) (p t) r C ⟨t, ht, rfl⟩
    rw [dist_comm, dist_eq_norm]
    linarith [hUniform t ht]
  have hDiff (t : ℝ) (ht : t ∈ Icc a b) : Real.sqrt ‖q (Q t) - q (p t)‖ ≤ ℓ := by
    have hDist : dist (Q t) (p t) < δ := by rw [dist_comm, dist_eq_norm]; linarith [hUniform t ht]
    have h := hClose _ (hQK t ht) _ (hpK t ht) hDist
    rw [dist_eq_norm] at h
    exact (Real.sqrt_le_sqrt h.le).trans_eq (Real.sqrt_sq hℓ.le)
  have hBerr : B * (2 * s) ≤ ε / 2 := by
    have hMul := (le_div_iff₀ (show 0 < 4 * (B + 1) by positivity)).1 hS₂
    nlinarith [mul_nonneg hs.le hB₀]
  have hLerr : ℓ * L ≤ ε / 2 := by
    have hl : ℓ * (2 * (L + 1)) = ε :=
      (div_mul_cancel₀ _ (by positivity : 2 * (L + 1) ≠ 0))
    nlinarith
  refine ⟨Q, hQ, hQa, hQb, fun t ht => hK' (hQK t ht), ?_⟩
  have hQC : ContinuousOn (q ∘ Q) (Icc a b) := hqK.comp hQ.continuous.continuousOn hQK
  have hPC : ContinuousOn (q ∘ p) (Icc a b) := hqK.comp hpc hpK
  have hQd : IntervalIntegrable (deriv Q) volume a b :=
    (contDiff_one_iff_deriv.1 hQ).2.intervalIntegrable a b
  have hInt := integral_transverseSpeed_le_add_error hab.le hQC hPC hQd
    hp.intervalIntegrable_deriv_of_finiteDimensional
    (fun t ht => hBound _ (hQK t ht)) (fun t ht => hBound _ (hpK t ht)) hDiff
  have hD' : (∫ t in a..b, ‖deriv Q t - deriv p t‖) ≤ 2 * s := by
    simpa only [norm_sub_rev] using hD
  change (∫ t in a..b, transverseSpeed (q (Q t)) (deriv Q t)) ≤
    (∫ t in a..b, transverseSpeed (q (p t)) (deriv p t)) +
      B * (∫ t in a..b, ‖deriv Q t - deriv p t‖) + ℓ * L at hInt
  linarith [mul_le_mul_of_nonneg_left hD' hB₀]

end Thurston
