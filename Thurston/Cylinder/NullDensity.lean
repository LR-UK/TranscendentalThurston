module

public import Thurston.Cylinder.DyadicWeight

@[expose] public section

/-! # The density of a null set (Stage 5.2, step 3a; Q0002 step L3)

Manuscript (proof of `prop:cylinder-asymptotic`): the vertical rays from the zeros and marks form a
null set; cover it by open sets `U_j` of small smooth area and use `∑_j 1_{U_j} ds₀`, whose density
is infinite on the rays.

* `chartTrace`, `bgInd`: the length element `1_U ds₀` in charts.
* `isDensityFamily_bgInd`: for open `U` it is a density.
* `densityArea_bgInd_iUnion_le`: the area of `1_U ds₀` for `U = ⋃ φ_m⁻¹(V_m)` is at most
  `∑_m ∫_{V_m} σ²`.
* `exists_open_bgInd_area_le`: an area-null set has open neighbourhoods `U` with
  `area(1_U ds₀) ≤ ε`.
* `nullWeight`, `nullDensity`, `exists_nullDensity`: with `area(1_{U_j} ds₀) ≤ η 2^{-(j+1)} 4^{-j}`,
  `ρ = ⨆_j 2^j 1_{U_j} ds₀` has area `≤ η`; its chosen weight `w = ⨆_j 2^j 1_{U_j}` is lower
  semicontinuous, infinite on `N` (`nullWeight_eq_top`), and `w σ ≤ ρ` (`nullWeight_mul_le`). The
  supremum with factors `2^j` replaces the manuscript's sum `∑_j 1_{U_j}`; it is infinite on `N`
  as well and fits the supremum lemmas of `DensityAlgebra`.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The trace of a set of `Y` in the chart at `x`. -/
def chartTrace (x : Y) (U : Set Y) : Set ℂ :=
  {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ U}

theorem isOpen_chartTrace (x : Y) {U : Set Y} (hU : IsOpen U) : IsOpen (chartTrace x U) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm hU

variable [IsManifold 𝓘(ℂ) ω Y] {ψ : PartitionOfUnity Y Y}

/-- The length element `1_U ds₀` in charts. -/
def bgInd (ψ : PartitionOfUnity Y Y) (U : Set Y) : Y → ℂ → ℝ≥0∞ := fun x =>
  (chartTrace x U).indicator (bgDensity ψ x)

/-- **`1_U ds₀` is a density** for open `U`. -/
theorem isDensityFamily_bgInd (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {U : Set Y} (hU : IsOpen U) : IsDensityFamily (bgInd ψ U) := by
  classical
  refine ⟨fun x => ((isDensityFamily_bgDensity hψ).1 x).indicator
    (isOpen_chartTrace x hU).measurableSet, fun x y => ?_⟩
  filter_upwards [(isDensityFamily_bgDensity hψ).2 x y] with z hlaw hz hzy
  have hτz : chartTransition y x z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (chartTransition y x z) = (chartAt ℂ x).symm z :=
    (chartAt ℂ y).left_inv hzy
  by_cases hU' : (chartAt ℂ x).symm z ∈ U
  · have h1 : z ∈ chartTrace x U := ⟨hz, hU'⟩
    have h2 : chartTransition y x z ∈ chartTrace y U := ⟨hτz, by rw [hsymm]; exact hU'⟩
    simp only [bgInd, indicator_of_mem h1, indicator_of_mem h2]
    exact hlaw hz hzy
  · have h1 : z ∉ chartTrace x U := fun h => hU' h.2
    have h2 : chartTransition y x z ∉ chartTrace y U := fun h => hU' (by rw [← hsymm]; exact h.2)
    simp only [bgInd, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

/-- **The area of `1_U ds₀`** for `U = ⋃_m φ_{k_m}⁻¹(V_m)` with open `V_m` in the chart targets. -/
theorem densityArea_bgInd_iUnion_le (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {ι : Type*} [Countable ι]
    {k : ι → Y} {V : ι → Set ℂ} (hV : ∀ m, IsOpen (V m))
    (hVt : ∀ m, V m ⊆ (chartAt ℂ (k m)).target) :
    densityArea (bgInd ψ (⋃ m, (chartAt ℂ (k m)).symm '' V m)) ≤
      ∑' m, ∫⁻ z in V m, bgDensity ψ (k m) z ^ 2 := by
  classical
  set A : ι → Set Y := fun m => (chartAt ℂ (k m)).symm '' V m with hA
  have hAo : ∀ m, IsOpen (A m) := fun m =>
    (chartAt ℂ (k m)).isOpen_image_symm_of_subset_target (hV m) (hVt m)
  have hAs : ∀ m, A m ⊆ (chartAt ℂ (k m)).source := fun m => by
    rintro _ ⟨z, hz, rfl⟩; exact (chartAt ℂ (k m)).map_target (hVt m hz)
  have hUo : IsOpen (⋃ m, A m) := isOpen_iUnion hAo
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  have hρ := isDensityFamily_bgDensity hψ
  -- chart images of the pieces `P i ∩ A m` in the chart at `k m`
  have himg : ∀ i m, chartAt ℂ (k m) '' (P i ∩ A m) =
      chartAt ℂ (k m) '' ((chartAt ℂ (k m)).source ∩ P i) ∩ V m := by
    intro i m
    ext z
    constructor
    · rintro ⟨p, ⟨hpP, v, hv, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨(chartAt ℂ (k m)).map_target (hVt m hv), hpP⟩, rfl⟩, ?_⟩
      rw [(chartAt ℂ (k m)).right_inv (hVt m hv)]; exact hv
    · rintro ⟨⟨p, ⟨hps, hpP⟩, rfl⟩, hv⟩
      exact ⟨p, ⟨hpP, _, hv, (chartAt ℂ (k m)).left_inv hps⟩, rfl⟩
  have hmeas : ∀ i m, MeasurableSet (chartAt ℂ (k m) '' (P i ∩ A m)) := fun i m => by
    rw [himg]
    refine MeasurableSet.inter ?_ (hV m).measurableSet
    refine s26v_a_measurableSet_inter (k m) (x i) subset_rfl (hPsm i).1 ?_ (hPsm i).2
    rw [(chartAt ℂ (k m)).image_source_eq_target]
    exact (chartAt ℂ (k m)).open_target.measurableSet
  calc densityArea (bgInd ψ (⋃ m, A m))
      ≤ ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, bgInd ψ (⋃ m, A m) (x i) z ^ 2 :=
        iInf_le_of_le x (iInf_le_of_le P (iInf_le_of_le ⟨hPsm, hPd, hPc⟩ le_rfl))
    _ ≤ ∑' i, ∑' m, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ A m), bgDensity ψ (x i) z ^ 2 := by
        refine tsum_le_tsum fun i => ?_
        have hT := (isOpen_chartTrace (x i) hUo).measurableSet
        calc ∫⁻ z in chartAt ℂ (x i) '' P i, bgInd ψ (⋃ m, A m) (x i) z ^ 2
            = ∫⁻ z in chartAt ℂ (x i) '' P i,
                (chartTrace (x i) (⋃ m, A m)).indicator (fun z => bgDensity ψ (x i) z ^ 2) z := by
              refine lintegral_congr fun z => ?_
              by_cases hz : z ∈ chartTrace (x i) (⋃ m, A m)
              · simp only [bgInd, indicator_of_mem hz]
              · simp only [bgInd, indicator_of_notMem hz]; simp
          _ = ∫⁻ z in chartAt ℂ (x i) '' P i ∩ chartTrace (x i) (⋃ m, A m),
                bgDensity ψ (x i) z ^ 2 := by
              rw [setLIntegral_indicator hT, inter_comm]
          _ ≤ ∫⁻ z in ⋃ m, chartAt ℂ (x i) '' (P i ∩ A m), bgDensity ψ (x i) z ^ 2 := by
              refine lintegral_mono_set ?_
              rintro z ⟨⟨p, hpP, rfl⟩, -, hpU⟩
              rw [(chartAt ℂ (x i)).left_inv ((hPsm i).1 hpP)] at hpU
              obtain ⟨m, hm⟩ := mem_iUnion.1 hpU
              exact mem_iUnion.2 ⟨m, p, ⟨hpP, hm⟩, rfl⟩
          _ ≤ ∑' m, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ A m), bgDensity ψ (x i) z ^ 2 :=
              lintegral_iUnion_le _ _
    _ = ∑' i, ∑' m, ∫⁻ z in chartAt ℂ (k m) '' (P i ∩ A m), bgDensity ψ (k m) z ^ 2 := by
        refine tsum_congr fun i => tsum_congr fun m => ?_
        exact lintegral_sq_chart_change hρ (k m) (x i) (inter_subset_right.trans (hAs m))
          (inter_subset_left.trans (hPsm i).1) (hmeas i m)
    _ = ∑' m, ∑' i, ∫⁻ z in chartAt ℂ (k m) '' (P i ∩ A m), bgDensity ψ (k m) z ^ 2 :=
        tsum_comm
    _ = ∑' m, ∫⁻ z in ⋃ i, chartAt ℂ (k m) '' (P i ∩ A m), bgDensity ψ (k m) z ^ 2 := by
        refine tsum_congr fun m => ?_
        rw [lintegral_iUnion (fun i => hmeas i m)]
        intro i i' hii'
        exact Disjoint.image (Disjoint.mono inter_subset_left inter_subset_left (hPd hii'))
          (chartAt ℂ (k m)).injOn (inter_subset_right.trans (hAs m))
          (inter_subset_right.trans (hAs m))
    _ ≤ ∑' m, ∫⁻ z in V m, bgDensity ψ (k m) z ^ 2 := by
        refine tsum_le_tsum fun m => lintegral_mono_set ?_
        rintro z hz
        obtain ⟨i, p, ⟨-, v, hv, rfl⟩, rfl⟩ := mem_iUnion.1 hz
        rw [(chartAt ℂ (k m)).right_inv (hVt m hv)]; exact hv


/-- **Small open neighbourhoods of a null set.** An area-null set has open neighbourhoods `U` with
`area(1_U ds₀) ≤ ε`. In each chart piece, cover the null trace inside `{σ < n}` by an open set of
Lebesgue measure `< ε_{i,n}/n²` (outer regularity). -/
theorem exists_open_bgInd_area_le (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {N : Set Y} (hN : IsAreaNull N)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : Set Y, IsOpen U ∧ N ⊆ U ∧ densityArea (bgInd ψ U) ≤ ε := by
  classical
  set e : ℕ → ℕ → ℝ≥0∞ := fun i n => ε * (2⁻¹) ^ (i + 1) * (2⁻¹) ^ (n + 1) with he_def
  have he : ∀ i n, e i n ≠ 0 := fun i n => by simp [e, hε]
  have hg : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hsum : ∑' p : ℕ × ℕ, e p.1 p.2 ≤ ε := by
    rw [tsum_prod]
    simp only [e]
    simp_rw [ENNReal.tsum_mul_left, hg, mul_one]
    rw [ENNReal.tsum_mul_left, hg, mul_one]
  have hnull : ∀ i, volume (chartTrace (x i) N) = 0 := fun i =>
    measure_eq_zero_iff_ae_notMem.2 ((hN (x i)).mono fun z hz h => hz h.1 h.2)
  set T : ℕ → ℕ → Set ℂ := fun i n =>
    (chartAt ℂ (x i)).target ∩ bgCoeff ψ (x i) ⁻¹' Iio (n : ℝ) with hT
  have hTo : ∀ i n, IsOpen (T i n) := fun i n =>
    (bgCoeff_continuousOn hψ (x i)).isOpen_inter_preimage (chartAt ℂ (x i)).open_target isOpen_Iio
  have hV : ∀ i n, ∃ V : Set ℂ, IsOpen V ∧ V ⊆ T i n ∧ chartTrace (x i) N ∩ T i n ⊆ V ∧
      volume V < e i n / (n : ℝ≥0∞) ^ 2 := by
    intro i n
    obtain ⟨W, hW, hWo, hWv⟩ := Set.exists_isOpen_lt_of_lt (μ := volume)
      (chartTrace (x i) N ∩ T i n) (e i n / (n : ℝ≥0∞) ^ 2) (by
        rw [measure_mono_null inter_subset_left (hnull i)]
        exact ENNReal.div_pos (he i n) (by simp))
    exact ⟨W ∩ T i n, hWo.inter (hTo i n), inter_subset_right, subset_inter hW inter_subset_right,
      (measure_mono inter_subset_left).trans_lt hWv⟩
  choose V hVo hVT hNV hVvol using hV
  have hVt : ∀ p : ℕ × ℕ, V p.1 p.2 ⊆ (chartAt ℂ (x p.1)).target := fun p =>
    (hVT p.1 p.2).trans inter_subset_left
  refine ⟨⋃ p : ℕ × ℕ, (chartAt ℂ (x p.1)).symm '' V p.1 p.2, isOpen_iUnion fun p =>
    (chartAt ℂ (x p.1)).isOpen_image_symm_of_subset_target (hVo _ _) (hVt p), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hP.2.2.symm ▸ mem_univ p : p ∈ ⋃ i, P i)
    have hps := (hP.1 i).1 hi
    have hzt : chartAt ℂ (x i) p ∈ (chartAt ℂ (x i)).target := (chartAt ℂ (x i)).map_source hps
    obtain ⟨n, hn⟩ := exists_nat_gt (bgCoeff ψ (x i) (chartAt ℂ (x i) p))
    have hzV : chartAt ℂ (x i) p ∈ V i n :=
      hNV i n ⟨⟨hzt, by rw [(chartAt ℂ (x i)).left_inv hps]; exact hp⟩, hzt, hn⟩
    exact mem_iUnion.2 ⟨(i, n), _, hzV, (chartAt ℂ (x i)).left_inv hps⟩
  · refine (densityArea_bgInd_iUnion_le hψ hP (k := fun p : ℕ × ℕ => x p.1)
      (V := fun p => V p.1 p.2) (fun p => hVo _ _) hVt).trans (le_trans (tsum_le_tsum fun p => ?_) hsum)
    calc ∫⁻ z in V p.1 p.2, bgDensity ψ (x p.1) z ^ 2
        ≤ ∫⁻ _ in V p.1 p.2, (p.2 : ℝ≥0∞) ^ 2 :=
          setLIntegral_mono' (hVo _ _).measurableSet fun z hz => by
            have hzT := hVT _ _ hz
            simp only [bgDensity, indicator_of_mem hzT.1]
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (le_of_lt hzT.2)
      _ = (p.2 : ℝ≥0∞) ^ 2 * volume (V p.1 p.2) := setLIntegral_const _ _
      _ ≤ (p.2 : ℝ≥0∞) ^ 2 * (e p.1 p.2 / (p.2 : ℝ≥0∞) ^ 2) := by gcongr; exact (hVvol _ _).le
      _ ≤ e p.1 p.2 := ENNReal.mul_div_le

/-- The chosen weight `⨆_j 2^j 1_{U_j}` of the null-set density, relative to `ds₀`. -/
def nullWeight (U : ℕ → Set Y) (p : Y) : ℝ≥0∞ :=
  ⨆ j : ℕ, (U j).indicator (fun _ => (2 : ℝ≥0∞) ^ j) p

/-- The null-set density `⨆_j 2^j 1_{U_j} ds₀`. -/
def nullDensity (ψ : PartitionOfUnity Y Y) (U : ℕ → Set Y) : Y → ℂ → ℝ≥0∞ := fun x z =>
  ⨆ j : ℕ, (2 : ℝ≥0∞) ^ j * bgInd ψ (U j) x z

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem lowerSemicontinuous_nullWeight {U : ℕ → Set Y} (hU : ∀ j, IsOpen (U j)) :
    LowerSemicontinuous (nullWeight U) :=
  lowerSemicontinuous_iSup fun j => (hU j).lowerSemicontinuous_indicator bot_le

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- The chosen weight is infinite on `⋂_j U_j`. -/
theorem nullWeight_eq_top {U : ℕ → Set Y} {p : Y} (hp : ∀ j, p ∈ U j) : nullWeight U p = ⊤ := by
  rw [nullWeight, iSup_eq_top]
  intro b hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
  refine ⟨n, ?_⟩
  rw [indicator_of_mem (hp n)]
  exact hn.trans (by exact_mod_cast Nat.lt_two_pow_self)

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Domination**: `w · σ ≤ ρ` at every point of every chart (equality in fact). -/
theorem nullWeight_mul_le (U : ℕ → Set Y) {x : Y} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    nullWeight U ((chartAt ℂ x).symm z) * bgDensity ψ x z ≤ nullDensity ψ U x z := by
  rw [nullWeight, ENNReal.iSup_mul]
  refine iSup_mono fun j => ?_
  by_cases hU : (chartAt ℂ x).symm z ∈ U j
  · rw [indicator_of_mem hU, bgInd, indicator_of_mem (show z ∈ chartTrace x (U j) from ⟨hz, hU⟩)]
  · rw [indicator_of_notMem hU, zero_mul]
    exact bot_le

/-- **The null-set density (step 3a).** An area-null set `N` has open neighbourhoods `U_j` such that
`ρ = ⨆_j 2^j 1_{U_j} ds₀` is a density of area `≤ η`, with a lower semicontinuous chosen weight
`w = ⨆_j 2^j 1_{U_j}` that is infinite on `N` and satisfies `w · σ ≤ ρ` everywhere. -/
theorem exists_nullDensity (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {N : Set Y} (hN : IsAreaNull N)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ U : ℕ → Set Y, (∀ j, IsOpen (U j)) ∧ (∀ j, N ⊆ U j) ∧
      IsDensityFamily (nullDensity ψ U) ∧ densityArea (nullDensity ψ U) ≤ η ∧
      LowerSemicontinuous (nullWeight U) ∧ (∀ p ∈ N, nullWeight U p = ⊤) := by
  set c : ℕ → ℝ≥0∞ := fun j => ((2 : ℝ≥0∞) ^ j) ^ 2 with hc
  have hc0 : ∀ j, c j ≠ 0 := fun j => by simp [c]
  have hct : ∀ j, c j ≠ ⊤ := fun j => by simp [c]
  have hε : ∀ j, η * (2⁻¹) ^ (j + 1) * (c j)⁻¹ ≠ 0 := fun j => by simp [hη, hct j]
  choose U hUo hNU hUa using fun j => exists_open_bgInd_area_le hψ hP hN (hε j)
  have hd : ∀ j, IsDensityFamily (fun x z => (2 : ℝ≥0∞) ^ j * bgInd ψ (U j) x z) := fun j =>
    (isDensityFamily_bgInd hψ (hUo j)).const_mul _
  have hg : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨U, hUo, hNU, isDensityFamily_iSup hd, ?_, lowerSemicontinuous_nullWeight hUo,
    fun p hp => nullWeight_eq_top fun j => hNU j hp⟩
  calc densityArea (nullDensity ψ U)
      ≤ ∑' j, densityArea (fun x z => (2 : ℝ≥0∞) ^ j * bgInd ψ (U j) x z) := densityArea_iSup_le hd
    _ = ∑' j, c j * densityArea (bgInd ψ (U j)) :=
        tsum_congr fun j => densityArea_const_mul_le (isDensityFamily_bgInd hψ (hUo j)) _ ⟨x, P, hP⟩
    _ ≤ ∑' j, c j * (η * (2⁻¹) ^ (j + 1) * (c j)⁻¹) := tsum_le_tsum fun j => by gcongr; exact hUa j
    _ = ∑' j, η * (2⁻¹) ^ (j + 1) := tsum_congr fun j => by
        rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (hc0 j) (hct j), mul_one]
    _ = η := by rw [ENNReal.tsum_mul_left, hg, mul_one]
end Thurston
