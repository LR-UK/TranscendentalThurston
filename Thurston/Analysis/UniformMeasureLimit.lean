module

public import Thurston.Analysis.UniformRayVariation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! # Finite limiting measures from uniform regional comparisons -/

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace Thurston

/-- A family of finite measures that is uniformly Cauchy on measurable
sets has a finite limiting measure with uniform convergence on those
sets. -/
theorem exists_limit_measure_of_uniform_region_cauchy
    {X : Type*} [MeasurableSpace X] (μ : ℝ → Measure X) [∀ t, IsFiniteMeasure (μ t)]
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ t ≥ t₀, ∀ B : Set X, MeasurableSet B →
      μ t B ≤ μ s B + ε ∧ μ s B ≤ μ t B + ε) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      (∀ B : Set X, MeasurableSet B → Tendsto (fun t => μ t B) atTop (𝓝 (ν B))) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B : Set X, MeasurableSet B →
        ν B ≤ μ t B + ε ∧ μ t B ≤ ν B + ε := by
  classical
  have hLim (B : Set X) (hB : MeasurableSet B) :
      ∃ b : ℝ, Tendsto (fun t => (μ t B).toReal) atTop (𝓝 b) := by
    apply cauchy_map_iff_exists_tendsto.1
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨t₀, ht₀⟩ := hC (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    let R : Set ℝ := range fun t : Ici t₀ => (μ t B).toReal
    refine ⟨R, ?_, ?_⟩
    · change ∀ᶠ t : ℝ in atTop, (μ t B).toReal ∈ R
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro _ ⟨⟨s, hs⟩, rfl⟩ _ ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨h₁, h₂⟩ := ht₀ s hs t ht B hB
      have hsN := measure_ne_top (μ s) B
      have htN := measure_ne_top (μ t) B
      have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hsN, ENNReal.ofReal_ne_top⟩) h₁
      have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htN, ENNReal.ofReal_ne_top⟩) h₂
      rw [ENNReal.toReal_add hsN ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (half_pos hε).le] at h₁'
      rw [ENNReal.toReal_add htN ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (half_pos hε).le] at h₂'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  let f (B : Set X) := if hB : MeasurableSet B then ENNReal.ofReal (hLim B hB).choose else 0
  have hf (B : Set X) (hB : MeasurableSet B) :
      Tendsto (fun t => μ t B) atTop (𝓝 (f B)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim B hB).choose_spec
    have hconv (t : ℝ) : ENNReal.ofReal ((μ t) B).toReal = μ t B :=
      ENNReal.ofReal_toReal (measure_ne_top (μ t) B)
    have hEq : ENNReal.ofReal ∘ (fun t : ℝ => ((μ t) B).toReal) = (fun t => μ t B) := funext hconv
    rw [hEq] at h
    simpa only [f, dite_eq_left hB] using h
  have hfFin (B : Set X) (hB : MeasurableSet B) : f B ≠ ⊤ := by
    simp only [f, dite_eq_left hB]
    exact ENNReal.ofReal_ne_top
  have hUnif (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B : Set X, MeasurableSet B →
        f B ≤ μ t B + ε ∧ μ t B ≤ f B + ε := by
    obtain ⟨t₀, ht₀⟩ := hC ε hε
    refine ⟨t₀, fun t ht B hB => ?_⟩
    have h₁ : ∀ᶠ s : ℝ in atTop, μ s B ≤ μ t B + ε :=
      (eventually_ge_atTop t₀).mono fun s hs => (ht₀ t ht s hs B hB).1
    have h₂ : ∀ᶠ s : ℝ in atTop, μ t B ≤ μ s B + ε :=
      (eventually_ge_atTop t₀).mono fun s hs => (ht₀ t ht s hs B hB).2
    exact ⟨le_of_tendsto (hf B hB) h₁, ge_of_tendsto ((hf B hB).add_const ε) h₂⟩
  have hEmpty : f ∅ = 0 := tendsto_nhds_unique (hf ∅ MeasurableSet.empty)
    (by simpa only [measure_empty] using tendsto_const_nhds)
  have hMon {B C : Set X} (hB : MeasurableSet B) (hC' : MeasurableSet C) (hBC : B ⊆ C) :
      f B ≤ f C :=
    le_of_tendsto_of_tendsto' (hf B hB) (hf C hC') fun _ => measure_mono hBC
  have hMonoUnion (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i)) (hm : Monotone U) :
      f (⋃ i, U i) = ⨆ i, f (U i) := by
    have hUm : MeasurableSet (⋃ i, U i) := MeasurableSet.iUnion hU
    refine le_antisymm ?_ (iSup_le fun i => hMon (hU i) hUm (subset_iUnion U i))
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
    have hδ : 0 < δ := ENNReal.half_pos (by exact_mod_cast hε.ne')
    obtain ⟨t, ht⟩ := hUnif δ hδ
    have hkeep : μ t (⋃ i, U i) ≤ (⨆ i, f (U i)) + δ := by
      apply le_of_tendsto' (tendsto_measure_iUnion_atTop (μ := μ t) hm)
      intro i
      exact ((ht t le_rfl (U i) (hU i)).2).trans (add_le_add (le_iSup (fun i => f (U i)) i) le_rfl)
    calc
      f (⋃ i, U i) ≤ μ t (⋃ i, U i) + δ := (ht t le_rfl _ hUm).1
      _ ≤ (⨆ i, f (U i)) + δ + δ := add_le_add hkeep le_rfl
      _ = (⨆ i, f (U i)) + ε := by rw [add_assoc, ENNReal.add_halves]
  have hUnion {U : ℕ → Set X} (hU : ∀ i, MeasurableSet (U i)) (hD : Pairwise (Disjoint on U)) :
      f (⋃ i, U i) = ∑' i, f (U i) := by
    let W (n : ℕ) : Set X := ⋃ i ∈ (Finset.range n : Set ℕ), U i
    have hW (n : ℕ) : MeasurableSet (W n) :=
      (Finset.range n).finite_toSet.measurableSet_biUnion fun i _ => hU i
    have hm : Monotone W := by
      intro m n hmn x hx
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨hi, hx⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, mem_iUnion.2
        ⟨Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hmn), hx⟩⟩
    have hUW : (⋃ n, W n) = ⋃ i, U i := by
      refine subset_antisymm (iUnion_subset fun n => iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion U i) ?_
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i + 1, mem_iUnion.2 ⟨i, mem_iUnion.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_self i), hi⟩⟩⟩
    have hSum (n : ℕ) : f (W n) = ∑ i ∈ Finset.range n, f (U i) := by
      apply tendsto_nhds_unique (hf (W n) (hW n))
      have h := tendsto_finsetSum (Finset.range n) fun i _ => hf (U i) (hU i)
      have he (t : ℝ) : (∑ i ∈ Finset.range n, μ t (U i)) = μ t (W n) :=
        (measure_biUnion_finset (fun _ _ _ _ hij => hD hij) fun i _ => hU i).symm
      simpa only [he] using h
    rw [← hUW, hMonoUnion W hW hm]
    simp only [hSum]
    exact ENNReal.tsum_eq_iSup_nat.symm
  let ν := Measure.ofMeasurable (fun B _ => f B) hEmpty (fun {U} hU hD => hUnion (U := U) hU hD)
  have hν (B : Set X) (hB : MeasurableSet B) : ν B = f B := Measure.ofMeasurable_apply B hB
  have hνfin : IsFiniteMeasure ν :=
    ⟨lt_top_iff_ne_top.2 (by rw [hν univ MeasurableSet.univ]; exact hfFin _ MeasurableSet.univ)⟩
  refine ⟨ν, hνfin, fun B hB => (hν B hB).symm ▸ hf B hB, ?_⟩
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := hUnif ε hε
  exact ⟨t₀, fun t ht B hB => (hν B hB).symm ▸ ht₀ t ht B hB⟩

/-- Absolute continuity with respect to a fixed reference measure
passes to the measurable-region limit. -/
theorem absolutelyContinuous_of_measure_region_limit
    {X : Type*} [MeasurableSpace X] (μ : ℝ → Measure X) {ρ ν : Measure X}
    (hAC : ∀ t, μ t ≪ ρ)
    (hlim : ∀ B : Set X, MeasurableSet B → Tendsto (fun t => μ t B) atTop (𝓝 (ν B))) :
    ν ≪ ρ := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hzero
  exact tendsto_nhds_unique (hlim B hB)
    (by simpa only [fun t => hAC t hzero] using tendsto_const_nhds)

end Thurston
