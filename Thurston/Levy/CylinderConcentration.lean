module

public import Thurston.Analysis.ComponentAC

@[expose] public section

/-! # Concentration on long cylinders from the small omitted flat area -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The moving-set estimate gives uniform absolute continuity over all late
times and all measurable regions in the original marking. -/
theorem eventually_uniformly_absoluteContinuous_of_area_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    (hac : ∀ t, lam t ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : ℝ, ∀ t ≥ s, ∀ B : Set X, MeasurableSet B →
      lam t B ≤ lam s B + ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ s : ℝ, ∀ t ≥ s,
      ∀ B : Set X, MeasurableSet B → μ B < δ → lam t B < ε := by
  classical
  intro ε hε
  by_contra! hn
  let δ (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n
  have hδ (n : ℕ) : 0 < δ n := by
    apply pos_iff_ne_zero.2
    exact pow_ne_zero n (ENNReal.inv_ne_zero.2 (by norm_num))
  choose t ht B hBm hB hlam using fun n : ℕ => hn (δ n) (hδ n) (n : ℝ)
  have hδ0 : Tendsto δ atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hμ : Tendsto (fun n => μ (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ0 (fun _ => by positivity)
      (fun n => (hB n).le)
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := ((component_ac μ lam hac hTV hBm hμ ht').eventually (Iio_mem_nhds hε)).exists
  exact (not_lt_of_ge (hlam n)) hn

/-- On a stable subsequence, the complement of the long cylinders has
vanishing transported mass once the compact parts have vanishing mass and
the remaining complement has arbitrarily small flat area. -/
theorem tendsto_mass_compl_long_cylinders_of_omitted_area {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    (hac : ∀ t, lam t ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : ℝ, ∀ t ≥ s, ∀ B : Set X, MeasurableSet B →
      lam t B ≤ lam s B + ε)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hgeom : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℕ → Set X, (∀ n, MeasurableSet (K n)) ∧
      Tendsto (fun n => lam (t n) (K n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, μ ((U n)ᶜ \ K n) < δ) :
    Tendsto (fun n => lam (t n) (U n)ᶜ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, s, hs⟩ :=
    eventually_uniformly_absoluteContinuous_of_area_comparison μ lam hac hTV (ε / 2) hε2
  obtain ⟨K, hKm, hK, hflat⟩ := hgeom δ hδ
  filter_upwards [ht.eventually_ge_atTop s, ENNReal.tendsto_nhds_zero.1 hK (ε / 2) hε2, hflat]
    with n hn hsmall hflat'
  have hμ := hs (t n) hn ((U n)ᶜ \ K n) ((hU n).compl.diff (hKm n)) hflat'
  have hsub : (U n)ᶜ ⊆ ((U n)ᶜ \ K n) ∪ K n := by
    intro x hx
    by_cases h : x ∈ K n
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  calc lam (t n) (U n)ᶜ ≤ lam (t n) (((U n)ᶜ \ K n) ∪ K n) := measure_mono hsub
    _ ≤ lam (t n) ((U n)ᶜ \ K n) + lam (t n) (K n) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hμ.le hsmall
    _ = ε := ENNReal.add_halves ε

end Thurston
