module

public import Thurston.Levy.CylinderConcentration
public import Thurston.Levy.ThinCylinderRay

@[expose] public section

/-! # Combining collars, cusps and compact parts on a stable subsequence -/

open Set Filter Function Topology MeasureTheory
open scoped ENNReal

namespace Thurston

/-- A sequence of compact-part masses either tends to zero or has a
subsequence on which the mass is bounded below by a positive constant. -/
theorem tendsto_mass_zero_or_exists_positive_subsequence (mass : ℕ → ℝ≥0∞) :
    Tendsto mass atTop (𝓝 0) ∨
      ∃ (ε : ℝ≥0∞) (σ : ℕ → ℕ), 0 < ε ∧ StrictMono σ ∧ ∀ n, ε ≤ mass (σ n) := by
  by_cases h : Tendsto mass atTop (𝓝 0)
  · exact Or.inl h
  · rw [ENNReal.tendsto_nhds_zero] at h
    push_neg at h
    obtain ⟨ε, hε, hfreq⟩ := h
    obtain ⟨σ, hσ, h⟩ := extraction_of_frequently_atTop hfreq
    exact Or.inr ⟨ε, σ, hε, hσ, fun n => (h n).le⟩

/-- If the compact parts carry vanishing mass, the collar and cusp area
bounds imply vanishing mass away from the long cylinders on the stable
subsequence. All the moving sets are expressed in the original marking. -/
theorem tendsto_mass_compl_long_cylinders_of_collar_and_cusp_cover
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    (hac : ∀ t, lam t ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : ℝ, ∀ t ≥ s, ∀ B : Set X, MeasurableSet B →
      lam t B ≤ lam s B + ε)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (C : ℝ → ℕ → Set X)
    (hCollar : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
      ∀ᶠ n in atTop, μ (C T n \ U n) < ENNReal.ofReal ε)
    (hCover : ∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ (K P : ℕ → Set X), (∀ n, MeasurableSet (K n)) ∧
        Tendsto (fun n => lam (t n) (K n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (U n)ᶜ \ K n ⊆ (C T n \ U n) ∪ P n ∧
          μ (P n) < ENNReal.ofReal ε) :
    Tendsto (fun n => lam (t n) (U n)ᶜ) atTop (𝓝 0) := by
  refine tendsto_mass_compl_long_cylinders_of_omitted_area μ lam hac hTV ht U hU ?_
  intro δ hδ
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  have hrt : r ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  have hreal : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrt
  let ε := r.toReal / 3
  have hε : 0 < ε := div_pos hreal (by norm_num)
  have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε < δ := by
    calc
      _ = ENNReal.ofReal (ε + ε) := (ENNReal.ofReal_add hε.le hε.le).symm
      _ < ENNReal.ofReal r.toReal := (ENNReal.ofReal_lt_ofReal_iff hreal).2 (by dsimp [ε]; linarith)
      _ = r := ENNReal.ofReal_toReal hrt
      _ ≤ δ := min_le_left _ _
  obtain ⟨T, hT, hCT⟩ := hCollar ε hε
  obtain ⟨K, P, hK, hlim, hcover⟩ := hCover T hT ε hε
  refine ⟨K, hK, hlim, ?_⟩
  filter_upwards [hCT, hcover] with n hn hcov
  calc
    _ ≤ μ ((C T n \ U n) ∪ P n) := measure_mono hcov.1
    _ ≤ μ (C T n \ U n) + μ (P n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add hn.le hcov.2.le
    _ < δ := hsum

/-- If every diverging sequence admits a stable subsequence with vanishing
compact-part mass and the stated collar and cusp bounds, the whole ray
concentrates on long cylinders. Together with the cylinder exit geometry,
this contradicts positive limiting total mass. -/
theorem false_of_stable_subsequence_collar_covers
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    (hac : ∀ t, lam t ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X,
      MeasurableSet B → lam s B ≤ lam t B + ε)
    {E K₀ : ℝ} {r : ℕ} (hE : 0 < E) (hr : 0 < r) (hK : 0 < K₀)
    (cyl : ℝ → Finset (Set X)) (hcard : ∀ t, (cyl t).card ≤ r)
    (hmeas : ∀ t, ∀ C ∈ cyl t, MeasurableSet C)
    (hmass : Tendsto (fun t => (lam t).real univ) atTop (𝓝 E))
    (hflat : ∀ t, ∀ C ∈ cyl t, ∃ A a b : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a b t ∧
      ∀ u, t < u → tiltedMod A a b u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C'))
    (hSubseq : let U (t : ℝ) := ⋃ C ∈ cyl t, C
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ (σ : ℕ → ℕ) (C : ℝ → ℕ → Set X), StrictMono σ ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
          ∀ᶠ n in atTop, μ (C T n \ U (t (σ n))) < ENNReal.ofReal ε) ∧
        ∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 < ε →
          ∃ (K P : ℕ → Set X), (∀ n, MeasurableSet (K n)) ∧
            Tendsto (fun n => lam (t (σ n)) (K n)) atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, (U (t (σ n)))ᶜ \ K n ⊆ (C T n \ U (t (σ n))) ∪ P n ∧
              μ (P n) < ENNReal.ofReal ε) : False := by
  let U (t : ℝ) := ⋃ C ∈ cyl t, C
  have hU (t : ℝ) : MeasurableSet (U t) := Finset.measurableSet_biUnion _ (hmeas t)
  have hsmall : Tendsto (fun t => lam t (U t)ᶜ) atTop (𝓝 0) := by
    apply tendsto_atTop_of_convergent_subsequence_of_every_sequence
    intro t ht
    obtain ⟨σ, C, hσ, hC, hK⟩ := hSubseq t ht
    refine ⟨σ, hσ, tendsto_mass_compl_long_cylinders_of_collar_and_cusp_cover μ lam hac ?_
      (ht.comp hσ.tendsto_atTop) (fun n => U (t (σ n))) (fun _ => hU _) C hC hK⟩
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := hTV ε hε
    exact ⟨s₀, fun t ht B hB => hs₀ t ht s₀ le_rfl B hB⟩
  have hsmallReal : Tendsto (fun t => (lam t).real (U t)ᶜ) atTop (𝓝 0) := by
    change Tendsto (fun t => (lam t (U t)ᶜ).toReal) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsmall
  apply thin_cylinder_contradiction_of_mass_concentration lam hE hr hK cyl hcard hmeas hmass
    hsmallReal ?_ hflat
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := hTV (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨s₀, fun s hs t ht B hB => ?_⟩
  have hall := hs₀ s hs t ht B hB
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hall
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hh

/-- Stable collar and cusp covers, together with the thin-cylinder
exit argument, produce a stable compact part carrying definite mass
on a sequence of ray times tending to infinity. -/
theorem exists_positive_compact_mass_of_stable_collar_covers
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    (hac : ∀ t, lam t ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X, MeasurableSet B →
      lam s B ≤ lam t B + ε)
    {E K₀ : ℝ} {r : ℕ} (hE : 0 < E) (hr : 0 < r) (hK : 0 < K₀)
    (cyl : ℝ → Finset (Set X))
    (hcard : ∀ t, (cyl t).card ≤ r)
    (hmeas : ∀ t, ∀ C ∈ cyl t, MeasurableSet C)
    (hmass : Tendsto (fun t => (lam t).real univ) atTop (𝓝 E))
    (hflat : ∀ t, ∀ C ∈ cyl t, ∃ A a b : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a b t ∧
      ∀ u, t < u → tiltedMod A a b u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C'))
    (StableCompact : (ℕ → ℝ) → (ℕ → Set X) → Prop)
    (hStable : ∀ t K σ, StrictMono σ → StableCompact t K → StableCompact (t ∘ σ) (K ∘ σ))
    (hSubseq : let U (t : ℝ) := ⋃ C ∈ cyl t, C
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        ∃ (σ : ℕ → ℕ) (C : ℝ → ℕ → Set X), StrictMono σ ∧
          (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
            ∀ᶠ n in atTop, μ (C T n \ U (t (σ n))) < ENNReal.ofReal ε) ∧
          ∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 < ε →
            ∃ (K P : ℕ → Set X), (∀ n, MeasurableSet (K n)) ∧ StableCompact (t ∘ σ) K ∧
              ∀ᶠ n in atTop, (U (t (σ n)))ᶜ \ K n ⊆ (C T n \ U (t (σ n))) ∪ P n ∧
                μ (P n) < ENNReal.ofReal ε) :
    ∃ (t : ℕ → ℝ) (K : ℕ → Set X) (a : ℝ≥0∞),
      Tendsto t atTop atTop ∧ StableCompact t K ∧ 0 < a ∧ ∀ n, a ≤ lam (t n) (K n) := by
  by_contra hnone
  apply false_of_stable_subsequence_collar_covers μ lam hac hTV hE hr hK cyl hcard hmeas hmass hflat
  dsimp only
  intro t ht
  obtain ⟨σ, C, hσ, hc, hCover⟩ := hSubseq t ht
  refine ⟨σ, C, hσ, hc, fun T hT ε hε => ?_⟩
  obtain ⟨K, P, hmeasK, hstable, hcov⟩ := hCover T hT ε hε
  refine ⟨K, P, hmeasK, ?_, hcov⟩
  rcases tendsto_mass_zero_or_exists_positive_subsequence (fun n => lam (t (σ n)) (K n)) with h | h
  · exact h
  · obtain ⟨a, τ, ha, hτ, hm⟩ := h
    exact (hnone ⟨t ∘ σ ∘ τ, K ∘ τ, a,
      (ht.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop,
      hStable (t ∘ σ) K τ hτ hstable, ha, hm⟩).elim

end Thurston
