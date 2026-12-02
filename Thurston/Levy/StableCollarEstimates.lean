module

public import Thurston.Levy.CollarSurfaceConcentration
public import Thurston.Levy.CollarFamilyArea
public import Thurston.Levy.CollarModeBound

@[expose] public section

/-! # The analytic estimates on the finite family of stable collars -/

open Set Filter MeasureTheory Topology Metric Complex LiZhongQC
open scoped ENNReal Real ContDiff Manifold

noncomputable section

namespace Thurston

/-- A finite family of embedded degenerating collars with uniformly
bounded end coefficients has a common subsequence with arbitrarily
small omitted flat area away from its fixed end bands. The differential
at each level has at most unit area. -/
theorem exists_subseq_small_omitted_surface_collar_area
    {I : Type*} [Finite I] {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, SecondCountableTopology (Y n)]
    [∀ n, Nonempty (Y n)] [∀ n, T2Space (Y n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, BorelSpace (Y n)]
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (B : (i : I) → (n : ℕ) → ConfAnnulus (Y n))
    (L : I → ℕ → ℝ) (hL : ∀ i, Tendsto (L i) atTop atTop)
    (hLpos : ∀ i n, 0 < L i n)
    (hB : ∀ i n, (B i n).dom = annulus 1 (Real.exp (L i n)))
    (Φ : I → ℕ → ℂ → ℂ) (M : I → ℝ) (hM₀ : ∀ i, 0 ≤ M i)
    (hΦ : ∀ i n, ∀ z ∈ (B i n).dom, pbQD (q n) (B i n).e z z = Φ i n z / z ^ 2)
    (hΦm : ∀ i n, Measurable (Φ i n))
    (hΦc : ∀ i n, ContinuousOn (Φ i n) (closedBall 0 (Real.exp (L i n)) \ ball 0 1))
    (hΦh : ∀ i n, ∀ z ∈ ball (0 : ℂ) (Real.exp (L i n)) \ closedBall 0 1,
      DifferentiableAt ℂ (Φ i n) z)
    (hM : ∀ i n z, ‖z‖ = 1 ∨ ‖z‖ = Real.exp (L i n) → ‖Φ i n z‖ ≤ M i)
    (hunit : ∀ n, quadDiffNorm (q n) ≤ 1)
    (hP : ∀ n, ∃ (x : ℕ → Y n) (P : ℕ → Set (Y n)), IsChartPartition _ x P)
    (hfin : ∀ n, densityArea (flatDensity (q n) univ) ≠ ⊤)
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ᶠ n in atTop, quadAreaMeasure (q (σ n))
        (⋃ i, (B i (σ n)).e '' annulus (Real.exp T) (Real.exp (L i (σ n) - T)) \
          longMaximalFlatCylinderRegion (q (σ n)) K₀) < ENNReal.ofReal ε := by
  let a (i : I) (n : ℕ) := (2 * π * Complex.I)⁻¹ *
    ∮ z in C(0, Real.exp (L i n)), z⁻¹ * Φ i n z
  have harea (i : I) (n : ℕ) :
      (∫⁻ z in annulus 1 (Real.exp (L i n)), ENNReal.ofReal (‖Φ i n z‖ / ‖z‖ ^ 2)) ≤ 1 := by
    have h := quadAreaMeasure_collar_omitted_eq (hq n) (B i n) (Φ i n) (hΦ i n)
      ((isOpen_annulus _ _).measurableSet) subset_rfl (U := ∅) (by simp)
    simp only [sdiff_empty, preimage_empty] at h
    rw [← hB i n]
    change (∫⁻ z in annulus (B i n).r₁ (B i n).r₂, ENNReal.ofReal (‖Φ i n z‖ / ‖z‖ ^ 2)) ≤ 1
    rw [← h]
    exact (measure_mono (subset_univ _)).trans ((quadAreaMeasure_univ (hq n)).trans_le (hunit n))
  have hbound i n : L i n * ‖a i n‖ ≤ (2 * π)⁻¹ :=
    log_length_mul_norm_collar_mean_le_of_unit_area (hLpos i n) (hΦm i n)
      (hΦc i n) (hΦh i n) (harea i n)
  obtain ⟨σ, δ, hσ, hMode⟩ := exists_common_subseq_collar_modes L a (fun i n => (hLpos i n).le) hbound
  refine ⟨σ, hσ, fun ε hε => ?_⟩
  apply exists_common_end_width_eventually_union_collar_omitted_area_lt
    (Y := fun n => Y (σ n)) (fun n => quadAreaMeasure (q (σ n)))
    (fun i n => B i (σ n)) (fun i n => L i (σ n))
    (fun n => longMaximalFlatCylinderRegion (q (σ n)) K₀) _ hε
  intro i η hη
  have hpos : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hhol (n : ℕ) : DifferentiableOn ℂ (Φ i (σ n) ∘ Complex.exp) (Thurston.strip 0 (L i (σ n))) := by
    intro w hw
    have hz : Complex.exp w ∈ ball (0 : ℂ) (Real.exp (L i (σ n))) \ closedBall 0 1 := by
      refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [Complex.norm_exp]
        exact Real.exp_lt_exp.2 hw.2
      · rw [mem_closedBall_zero_iff, Complex.norm_exp]
        exact (Real.one_lt_exp_iff.2 hw.1).not_ge
    exact ((hΦh i (σ n) _ hz).comp w Complex.differentiableAt_exp).differentiableWithinAt
  exact exists_end_width_eventually_surface_collar_omitted_area_lt
    (Y := fun n => Y (σ n)) (fun n => q (σ n)) (fun n => hq (σ n)) (fun n => B i (σ n))
    (fun n => L i (σ n)) ((hL i).comp hσ.tendsto_atTop) (fun n => hB i (σ n))
    (fun n => Φ i (σ n)) (fun n => a i (σ n)) (div_nonneg (hM₀ i) hpos.le)
    (fun n => hΦ i (σ n)) (hMode i) (Eventually.of_forall hhol)
    (Eventually.of_forall fun n w hw₁ hw₂ => norm_sub_collar_mean_le_logarithmic
      (hLpos i (σ n)) (hΦc i (σ n)) (hΦh i (σ n)) (hM i (σ n)) hw₁ hw₂)
    hK₀ (fun n => hP (σ n)) (fun n => hfin (σ n)) hη

end Thurston
