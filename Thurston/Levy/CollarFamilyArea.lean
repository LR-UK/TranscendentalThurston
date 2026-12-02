module

public import Thurston.Modulus.CurveModulus

@[expose] public section

/-! # A single end width suffices for the finitely many degenerating collars -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The bounded constant-mode masses of a finite family of collars
converge simultaneously along a further subsequence. -/
theorem exists_common_subseq_collar_modes {I : Type*} [Finite I]
    (L : I → ℕ → ℝ) (a : I → ℕ → ℂ) {C : ℝ}
    (hL : ∀ i n, 0 ≤ L i n) (ha : ∀ i n, L i n * ‖a i n‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (δ : I → ℝ), StrictMono σ ∧
      ∀ i, Tendsto (fun n => L i (σ n) * ‖a i (σ n)‖) atTop (𝓝 (δ i)) := by
  let K := Icc (0 : ℝ) C
  letI : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  let x (n : ℕ) (i : I) : K :=
    ⟨L i n * ‖a i n‖, mul_nonneg (hL i n) (norm_nonneg _), ha i n⟩
  obtain ⟨δ, σ, hσ, hδ⟩ := CompactSpace.tendsto_subseq x
  refine ⟨σ, fun i => (δ i : ℝ), hσ, fun i => ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.1 hδ i)

/-- On a stable subsequence, the estimates on each collar combine into one
estimate with a common end width and arbitrarily small total omitted area. -/
theorem exists_common_end_width_eventually_union_collar_omitted_area_lt
    {I : Type*} [Finite I] {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, MeasurableSpace (Y n)]
    (area : (n : ℕ) → Measure (Y n)) (B : (i : I) → (n : ℕ) → ConfAnnulus (Y n))
    (L : I → ℕ → ℝ) (U : (n : ℕ) → Set (Y n))
    (harea : ∀ i ε, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      area n ((B i n).e '' annulus (Real.exp T) (Real.exp (L i n - T)) \ U n) <
        ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      area n (⋃ i, (B i n).e '' annulus (Real.exp T) (Real.exp (L i n - T)) \ U n) <
        ENNReal.ofReal ε := by
  classical
  letI := Fintype.ofFinite I
  let N : ℝ := Fintype.card I
  let a := ε / (N + 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have ha : 0 < a := div_pos hε (by positivity)
  choose T hT hloc using fun i => harea i a ha
  obtain ⟨b, hb⟩ := (finite_range T).bddAbove
  let W := max 1 b
  have hTW i : T i ≤ W := (hb (mem_range_self i)).trans (le_max_right _ _)
  refine ⟨W, le_max_left _ _, ?_⟩
  filter_upwards [Filter.eventually_all.2 hloc] with n hn
  let E (i : I) := (B i n).e '' annulus (Real.exp W) (Real.exp (L i n - W)) \ U n
  have he (i : I) : area n (E i) ≤ ENNReal.ofReal a := by
    refine le_trans (measure_mono (sdiff_subset_sdiff_left (image_mono ?_))) (hn i).le
    exact annulus_subset_annulus (Real.exp_le_exp.2 (hTW i))
      (Real.exp_le_exp.2 (sub_le_sub_left (hTW i) _))
  refine (measure_iUnion_fintype_le (area n) E).trans_lt ?_
  refine (Finset.sum_le_sum fun i _ => he i).trans_lt ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ha.le)]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change N * a < ε
  dsimp [a]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < N + 1)]
  nlinarith

end Thurston
