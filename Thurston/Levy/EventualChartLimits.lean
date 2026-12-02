module

public import Thurston.Levy.CommonChartLimits

@[expose] public section

/-! # Mass retained on eventually available compact chart patches -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- A patch can be used from the first stage at which it is defined. A lower
area bound on one compact subset then survives in the common limit. -/
theorem exists_common_subseq_of_eventual_chart_bounds {I : Type*} [Countable I]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i)) (F : ℕ → I → ℂ → ℂ)
    (C : I → ℝ≥0∞) (hCf : ∀ i, C i ≠ ⊤)
    (hF : ∀ i, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n i) (U i) ∧
      (∫⁻ z in U i, ‖F n i z‖ₑ) ≤ C i) :
    ∃ (σ : ℕ → ℕ) (Q : I → ℂ → ℂ), StrictMono σ ∧ ∀ i,
      DifferentiableOn ℂ (Q i) (U i) ∧
      TendstoLocallyUniformlyOn (fun n => F (σ n) i) (Q i) atTop (U i) ∧
      (∫⁻ z in U i, ‖Q i z‖ₑ) ≤ C i ∧
      ∀ K ⊆ U i, IsCompact K →
        Tendsto (fun n => ∫ z in K, ‖F (σ n) i z‖) atTop (𝓝 (∫ z in K, ‖Q i z‖)) := by
  classical
  let P (n : ℕ) (i : I) := DifferentiableOn ℂ (F n i) (U i) ∧
    (∫⁻ z in U i, ‖F n i z‖ₑ) ≤ C i
  let G (n : ℕ) (i : I) := if P n i then F n i else 0
  have hG (n : ℕ) (i : I) : DifferentiableOn ℂ (G n i) (U i) ∧
      (∫⁻ z in U i, ‖G n i z‖ₑ) ≤ C i := by
    by_cases hn : P n i
    · simpa only [G, if_pos hn] using hn
    · simp [G, hn, differentiableOn_const]
  obtain ⟨σ, Q, hσ, hQ⟩ := exists_common_subseq_holomorphic_coefficients U hU G
    (fun n i => (hG n i).1) C hCf (fun n i => (hG n i).2)
  refine ⟨σ, Q, hσ, fun i => ?_⟩
  obtain ⟨hQhol, hconv⟩ := hQ i
  have he : (fun n => G (σ n) i) =ᶠ[atTop] (fun n => F (σ n) i) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hF i)] with n hn
    exact if_pos hn
  refine ⟨hQhol, ?_, ?_, ?_⟩
  · intro u hu z hz
    obtain ⟨V, hV, huv⟩ := hconv u hu z hz
    refine ⟨V, hV, ?_⟩
    filter_upwards [he, huv] with n hn hv
    intro w hw
    exact (congrFun hn w) ▸ hv w hw
  · have hm n : AEMeasurable (fun z => ‖G (σ n) i z‖ₑ) (volume.restrict (U i)) :=
      ((hG (σ n) i).1.continuousOn.aestronglyMeasurable (hU i).measurableSet).eNorm
    calc (∫⁻ z in U i, ‖Q i z‖ₑ) =
        ∫⁻ z in U i, liminf (fun n => ‖G (σ n) i z‖ₑ) atTop := by
          apply setLIntegral_congr_fun (hU i).measurableSet
          intro z hz
          exact (((continuous_eNorm.tendsto _).comp (hconv.tendsto_at hz)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ z in U i, ‖G (σ n) i z‖ₑ) atTop := lintegral_liminf_le' hm
      _ ≤ C i := liminf_le_of_frequently_le'
        (Eventually.of_forall fun n => (hG (σ n) i).2).frequently
  · intro K hKU hK
    let μ := volume.restrict K
    have hKm := hK.isClosed.measurableSet
    letI : IsFiniteMeasure μ := ⟨by
      change volume.restrict K univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    have hB := isLocallyBoundedOn_of_holomorphic_area_bound (hU i)
      (fun n => (hG n i).1) (hCf i) (fun n => (hG n i).2)
    obtain ⟨A, hA⟩ := TauCeti.isLocallyBoundedOn_def.1 hB K hKU hK
    have hi : Tendsto (fun n => ∫ z in K, ‖G (σ n) i z‖) atTop (𝓝 (∫ z in K, ‖Q i z‖)) := by
      exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => A)
        (fun n => (((hG (σ n) i).1.continuousOn.mono hKU).aestronglyMeasurable hKm).norm)
        (integrable_const _) (fun n => (ae_restrict_mem hKm).mono fun z hz => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hA (σ n) z hz)
        ((ae_restrict_mem hKm).mono fun z hz =>
          (continuous_norm.tendsto _).comp (hconv.tendsto_at (hKU hz)))
    exact hi.congr' (he.mono fun n hn => congrArg (fun f : ℂ → ℂ => ∫ z in K, ‖f z‖) hn)

/-- An eventual positive area lower bound on a compact chart forces its
limiting coefficient to be nonzero somewhere on that compact subset. -/
theorem exists_ne_zero_on_of_compact_area_limit {K : Set ℂ} {Q : ℂ → ℂ} {m : ℝ}
    (hm : 0 < m) {A : ℕ → ℝ} (hA : ∀ᶠ n in atTop, m ≤ A n)
    (hconv : Tendsto A atTop (𝓝 (∫ z in K, ‖Q z‖))) :
    ∃ z ∈ K, Q z ≠ 0 := by
  by_contra! hzero
  have he : (∫ z in K, ‖Q z‖) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
    simp [hzero z hz]
  exact (not_le_of_gt hm) (he ▸ ge_of_tendsto hconv hA)

end Thurston
