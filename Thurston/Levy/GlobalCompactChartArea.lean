module

public import Thurston.Levy.GlobalChartArea
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

/-! # Total area from finite compact placements in the limiting charts -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section
namespace Thurston

/-- Only compact subpieces of finitely many disjoint partition
pieces need be placed at once. Inner regularity gives the area
bound on the complete limiting surface. -/
theorem quadDiffNorm_le_of_eventual_compact_chart_area_bounds
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a : ℕ → X} {P : ℕ → Set X}
    (hP : IsChartPartition X a P) (F : ℕ → ℕ → ℂ → ℂ) {C : ℝ≥0∞}
    (hF : ∀ n i, ContinuousOn (F n i) (chartAt ℂ (a i) '' P i))
    (hconv : ∀ i z, z ∈ chartAt ℂ (a i) '' P i →
      Tendsto (fun n => F n i z) atTop (𝓝 (q (a i) z)))
    (hLocal : ∀ i, (∫⁻ z in chartAt ℂ (a i) '' P i, ‖q (a i) z‖ₑ) ≠ ⊤)
    (hC : ∀ (s : Finset ℕ) (K : ℕ → Set ℂ),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ chartAt ℂ (a i) '' P i) →
        ∀ᶠ n in atTop, (∑ i ∈ s, ∫⁻ z in K i, ‖F n i z‖ₑ) ≤ C) :
    quadDiffNorm q ≤ C := by
  classical
  let D (i : ℕ) := chartAt ℂ (a i) '' P i
  let Q (i : ℕ) := q (a i)
  let μ (i : ℕ) : Measure ℂ := volume.withDensity ((D i).indicator (fun z => ‖Q i z‖ₑ))
  have hD (i : ℕ) : MeasurableSet (D i) := (hP.1 i).2
  have hμ (i : ℕ) : μ i univ = ∫⁻ z in D i, ‖Q i z‖ₑ := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_indicator (hD i)]
  haveI (i : ℕ) : IsFiniteMeasure (μ i) := ⟨by rw [hμ i]; exact (hLocal i).lt_top⟩
  have hμS (i : ℕ) (K : Set ℂ) (hK : MeasurableSet K) (hKD : K ⊆ D i) :
      μ i K = ∫⁻ z in K, ‖Q i z‖ₑ := by
    dsimp only [μ]
    rw [withDensity_apply _ hK]
    exact setLIntegral_congr_fun hK (fun z hz => indicator_of_mem (hKD hz) _)
  have hQ (i : ℕ) : ContinuousOn (Q i) (D i) := by
    have hqd : ∀ x, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq.2
    exact (hqd (a i)).continuousOn.mono (image_subset_iff.2 fun _ hx =>
      (chartAt ℂ (a i)).map_source ((hP.1 i).1 hx))
  have hsum (s : Finset ℕ) : (∑ i ∈ s, ∫⁻ z in D i, ‖Q i z‖ₑ) ≤ C := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let δ : ℝ := (ε : ℝ) / ((s.card : ℝ) + 1)
    have hδ : 0 < δ := div_pos (by exact_mod_cast hε) (by positivity)
    have hChoose (i : ℕ) : ∃ K ⊆ D i, IsCompact K ∧
        μ i (D i) < μ i K + ENNReal.ofReal δ :=
      (hD i).exists_isCompact_lt_add (measure_ne_top (μ i) (D i)) (ENNReal.ofReal_pos.2 hδ).ne'
    choose K hKD hK hClose using hChoose
    have hKsum := sum_chart_area_le_of_eventual_bound K (fun i => (hK i).isClosed.measurableSet)
      F Q (fun n i => (hF n i).mono (hKD i)) (fun i => (hQ i).mono (hKD i))
      (fun i z hz => hconv i z (hKD i hz)) s (hC s K hK hKD)
    have hErr : (∑ _i ∈ s, ENNReal.ofReal δ) ≤ (ε : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by
        have h : δ * ((s.card : ℝ) + 1) = (ε : ℝ) := div_mul_cancel₀ _ (by positivity)
        linarith [hδ.le, h])
    calc (∑ i ∈ s, ∫⁻ z in D i, ‖Q i z‖ₑ) ≤
        ∑ i ∈ s, ((∫⁻ z in K i, ‖Q i z‖ₑ) + ENNReal.ofReal δ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← hμS i (D i) (hD i) subset_rfl, ← hμS i (K i) (hK i).isClosed.measurableSet (hKD i)]
          exact (hClose i).le
      _ ≤ C + ε := by rw [Finset.sum_add_distrib]; exact add_le_add hKsum hErr
  unfold quadDiffNorm
  rw [s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hP]
  simp only [one_mul, ofReal_norm]
  rw [tsum_eq_iSup_sum]
  exact iSup_le hsum

end Thurston