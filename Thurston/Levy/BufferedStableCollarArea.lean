module

public import Thurston.Levy.BufferedCollarData
public import Thurston.Levy.StableCollarEstimates

@[expose] public section

/-! # The flat-area estimate on buffered collars of a stable limit -/

open Set Filter MeasureTheory Topology Metric LiZhongQC
open scoped ENNReal ContDiff Manifold
noncomputable section
namespace Thurston

/-- Buffered conformal collars give the logarithmic coefficients and
all area bounds used in the finite-family concentration estimate. -/
theorem exists_subseq_small_omitted_area_of_buffered_collars
    {I : Type*} [Finite I] {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, SecondCountableTopology (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (q : ∀ n, Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n)) (hunit : ∀ n, quadDiffNorm (q n) ≤ 1)
    (E : ∀ i : I, ∀ n : ℕ, ConfAnnulus (Y n))
    (L : I → ℕ → ℝ) (hL : ∀ i, Tendsto (L i) atTop atTop) (hLpos : ∀ i n, 0 < L i n)
    (η : I → ℝ) (hη : ∀ i, 0 < η i)
    (hClosed : ∀ i n, closedBall (0 : ℂ) (Real.exp (L i n)) \ ball 0 1 ⊆ (E i n).dom)
    (hBuffer : ∀ i n z, ‖z‖ = 1 ∨ ‖z‖ = Real.exp (L i n) →
      closedBall z (η i * ‖z‖) ⊆ (E i n).dom)
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ᶠ n in atTop, quadAreaMeasure (q (σ n))
        ((⋃ i, (E i (σ n)).e '' annulus (Real.exp T) (Real.exp (L i (σ n) - T))) \
          longMaximalFlatCylinderRegion (q (σ n)) K₀) < ENNReal.ofReal ε := by
  classical
  choose B Φ hMap hDom hCoeff hMeas hCont hDiff hBound using
    fun i n => exists_logarithmic_coeff_of_buffered_collar (hq n) (hunit n)
      (E i n) (hLpos i n) (hClosed i n) (hη i) (hBuffer i n)
  have hPartition (n : ℕ) : ∃ (x : ℕ → Y n) (P : ℕ → Set (Y n)), IsChartPartition _ x P := by
    obtain ⟨x, P, hP, -⟩ := s82cmp_exists_chartPartition (fun y : Y n => (chartAt ℂ y).source)
      (fun y => (chartAt ℂ y).open_source) (fun y => mem_chart_source ℂ y) (fun _ => subset_rfl)
    exact ⟨x, P, hP⟩
  have hFinite (n : ℕ) : densityArea (flatDensity (q n) univ) ≠ ⊤ := by
    obtain ⟨x, P, hP⟩ := hPartition n
    have hm (y : Y n) :
        MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ (univ : Set (Y n))} := by
      simpa using (chartAt ℂ y).open_target.measurableSet
    have he : densityArea (flatDensity (q n) univ) = quadDiffNorm (q n) := by
      rw [densityArea_flatDensity_eq_partition hP hm (isDensityFamily_flatDensity (hq n) hm)]
      unfold quadDiffNorm
      simpa only [inter_univ, one_mul] using
        (s26v_surfaceIntegral_eq_tsum (hq n) (fun _ => 1) hP).symm
    rw [he]
    exact ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hunit n)
  let M (i : I) := (Real.pi * η i ^ 2)⁻¹
  have hM (i : I) : 0 ≤ M i := inv_nonneg.2 (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  obtain ⟨σ, hσ, h⟩ := exists_subseq_small_omitted_surface_collar_area q hq B L hL hLpos hDom
    Φ M hM hCoeff hMeas hCont hDiff hBound hunit hPartition hFinite hK₀
  refine ⟨σ, hσ, fun ε hε => ?_⟩
  obtain ⟨T, hT, ht⟩ := h ε hε
  refine ⟨T, hT, ?_⟩
  filter_upwards [ht] with n hn
  have hU : (⋃ i, (B i (σ n)).e '' annulus (Real.exp T) (Real.exp (L i (σ n) - T))) =
      ⋃ i, (E i (σ n)).e '' annulus (Real.exp T) (Real.exp (L i (σ n) - T)) := by
    apply iUnion_congr
    intro i
    rw [hMap i (σ n)]
  rwa [← iUnion_sdiff, hU] at hn

end Thurston
