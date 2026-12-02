module

public import Thurston.Analysis.FixedMarkingVariation
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! # Uniform area control and compact capture in the fixed regular domain -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The bound in the paper tends uniformly to zero for all pairs of late
times, so it controls the same arbitrary reference region at those times. -/
theorem eventually_uniform_region_variation_of_energy_bound
    {X : Type*} [MeasurableSpace X] (lam : ℝ → Measure X)
    {E : ℝ} (hE₀ : 0 ≤ E) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 E)) (heE : ∀ t ≥ 0, e t ≤ E)
    (hbound : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ B : Set X, MeasurableSet B →
      let δ := ENNReal.ofReal (e t - e s + 2 * Real.sqrt (2 * E * (e t - e s)))
      lam t B ≤ lam s B + δ ∧ lam s B ≤ lam t B + δ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X, MeasurableSet B →
      lam t B ≤ lam s B + ε ∧ lam s B ≤ lam t B + ε := by
  let δ (s : ℝ) := ENNReal.ofReal (E - e s + 2 * Real.sqrt (2 * E * (E - e s)))
  have hl : Tendsto (fun s => E - e s) atTop (𝓝 0) := by
    have h : Tendsto (fun _ : ℝ => E) atTop (𝓝 E) := tendsto_const_nhds
    simpa only [sub_self] using h.sub he
  have hsqrt : Tendsto (fun s => Real.sqrt (2 * E * (E - e s))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (2 * E * (0 : ℝ))).comp (hl.const_mul (2 * E))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def, δ, mul_zero, add_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 + 2 * 0 : ℝ)).comp (hl.add (hsqrt.const_mul 2))
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hδ ε hε)
  have hle (s t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal (e t - e s + 2 * Real.sqrt (2 * E * (e t - e s))) ≤ δ s := by
    apply ENNReal.ofReal_le_ofReal
    have hdiff := sub_le_sub_right (heE t ht) (e s)
    exact add_le_add hdiff (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiff (by positivity))) (by positivity))
  refine ⟨max s₀ 0, fun s hs t ht B hB => ?_⟩
  have hs₀' : s₀ ≤ s := (le_max_left _ _).trans hs
  have ht₀' : s₀ ≤ t := (le_max_left _ _).trans ht
  have hs' : 0 ≤ s := (le_max_right _ _).trans hs
  have ht' : 0 ≤ t := (le_max_right _ _).trans ht
  rcases le_total s t with hst | hts
  · obtain ⟨h₁, h₂⟩ := hbound s t hs' hst B hB
    have h := (hle s t ht').trans (hs₀ s hs₀')
    exact ⟨h₁.trans (add_le_add le_rfl h), h₂.trans (add_le_add le_rfl h)⟩
  · obtain ⟨h₁, h₂⟩ := hbound t s ht' hts B hB
    have h := (hle t s hs').trans (hs₀ t ht₀')
    exact ⟨h₂.trans (add_le_add le_rfl h), h₁.trans (add_le_add le_rfl h)⟩

/-- Late measures with small exterior mass and uniform regional comparison
put almost all their mass on one fixed compact subset of the regular domain. -/
theorem exists_fixed_compact_of_vanishing_exterior_and_variation
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)] [∀ t, (lam t).InnerRegularCompactLTTop]
    {V : Set X} (hV : MeasurableSet V)
    (hV₀ : Tendsto (fun t => lam t Vᶜ) atTop (𝓝 0))
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X,
      MeasurableSet B → lam t B ≤ lam s B + ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, K ⊆ V ∧ IsCompact K ∧
      ∃ t₀ : ℝ, ∀ t ≥ t₀, lam t Kᶜ ≤ ε := by
  intro ε hε
  let δ := (ε / 2) / 2
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hδ : 0 < δ := ENNReal.half_pos hhalf.ne'
  obtain ⟨t₀, hTV₀⟩ := hTV (ε / 2) hhalf
  obtain ⟨s, hVsmall, hs⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hV₀ δ hδ).and (eventually_ge_atTop t₀)).exists
  obtain ⟨K, hKV, hK, hmass⟩ := hV.exists_isCompact_lt_add (measure_ne_top (lam s) _) hδ.ne'
  have hKm := hK.isClosed.measurableSet
  have hSplit : lam s K + lam s (V \ K) = lam s V := by
    have he : K ∪ (V \ K) = V := by
      ext x
      constructor
      · rintro (hx | hx)
        exacts [hKV hx, hx.1]
      · intro hx
        by_cases hk : x ∈ K
        · exact Or.inl hk
        · exact Or.inr ⟨hx, hk⟩
    have hd : Disjoint K (V \ K) := Set.disjoint_left.2 fun x hx h => h.2 hx
    rw [← measure_union hd (hV.diff hKm), he]
  have hdiff : lam s (V \ K) ≤ δ := by
    by_contra h
    have he : lam s K + δ ≤ lam s K + lam s (V \ K) := add_le_add le_rfl (le_of_not_ge h)
    exact (not_lt_of_ge (he.trans_eq hSplit)) hmass
  have hco : Kᶜ ⊆ Vᶜ ∪ (V \ K) := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inr ⟨hv, hx⟩
    · exact Or.inl hv
  refine ⟨K, hKV, hK, t₀, fun t ht => ?_⟩
  have hbad : lam s Kᶜ ≤ ε / 2 := by
    calc lam s Kᶜ ≤ lam s (Vᶜ ∪ (V \ K)) := measure_mono hco
      _ ≤ lam s Vᶜ + lam s (V \ K) := measure_union_le _ _
      _ ≤ δ + δ := add_le_add hVsmall hdiff
      _ = ε / 2 := ENNReal.add_halves _
  exact ((hTV₀ s hs t ht Kᶜ hKm.compl).trans (add_le_add hbad le_rfl)).trans_eq
    (ENNReal.add_halves _)

end Thurston
