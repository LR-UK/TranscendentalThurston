module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Thurston.Cylinder.AreaClause
public import Thurston.Cylinder.NullDensity
public import Thurston.Cylinder.ExactDensity
public import Thurston.Cylinder.DyadicWeight

@[expose] public section

/-! # The background terms of the auxiliary density (assembly)

* `bgInd_univ`, `densityArea_bgDensity_ne_top`: on a compact surface `ds₀` has finite area (finite
  cover by chart balls with compact closure in the chart targets, `densityArea_bgInd_iUnion_le`).
* `lowerSemicontinuous_indicator_const`, `indicator_mul_bgDensity_le`: the weight `N 1_O`.
* `exists_open_const_bgInd_area_le`: `O ⊇ E` with `area(N 1_O ds₀) ≤ η`.
* `densityArea_const_bgDensity`, `exists_eps_bgDensity_area_le`: `area(ε ds₀) = ε² area(ds₀) ≤ η`.
* `exists_aux_density`: the four-term auxiliary density (ε ds₀, N 1_O ds₀, null density, flow term).
* `exists_base_density`: the density on the base for a given auxiliary cost (cylinder ⊔ auxiliary).
-/

open Set Filter Topology MeasureTheory Metric LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {ψ : PartitionOfUnity Y Y}

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem bgInd_univ : bgInd ψ univ = bgDensity ψ := by
  funext x z
  by_cases hz : z ∈ (chartAt ℂ x).target
  · have : z ∈ chartTrace x univ := ⟨hz, mem_univ _⟩
    simp only [bgInd, indicator_of_mem this]
  · have : z ∉ chartTrace x univ := fun h => hz h.1
    simp only [bgInd, indicator_of_notMem this, bgDensity, indicator_of_notMem hz]

/-- **`ds₀` has finite area on a compact surface.** -/
theorem densityArea_bgDensity_ne_top [CompactSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) : densityArea (bgDensity ψ) ≠ ⊤ := by
  classical
  -- a chart ball with compact closure in the target around each point
  have hball : ∀ y : Y, ∃ r > 0, closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target := fun y =>
    nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ y).open_target.mem_nhds
      ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
  choose r hr hrt using hball
  set U : Y → Set Y := fun y => (chartAt ℂ y).symm '' ball (chartAt ℂ y y) (r y) with hU
  have hUo : ∀ y, IsOpen (U y) := fun y =>
    (chartAt ℂ y).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (hrt y))
  have hyU : ∀ y, y ∈ U y := fun y =>
    ⟨chartAt ℂ y y, mem_ball_self (hr y), (chartAt ℂ y).left_inv (mem_chart_source ℂ y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun y _ => mem_iUnion.2 ⟨y, hyU y⟩
  have hcov : (⋃ m : s, (chartAt ℂ (m : Y)).symm '' ball (chartAt ℂ (m : Y) m) (r m)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    exact mem_iUnion.2 ⟨⟨m, hm⟩, hym⟩
  have h := densityArea_bgInd_iUnion_le hψ hP (k := fun m : s => (m : Y))
    (V := fun m : s => ball (chartAt ℂ (m : Y) m) (r m)) (fun _ => isOpen_ball)
    (fun m => ball_subset_closedBall.trans (hrt m))
  rw [hcov, bgInd_univ] at h
  refine ne_top_of_le_ne_top ?_ h
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun m _ => ?_
  -- a bounded continuous coefficient on a compact ball
  have hK : IsCompact (closedBall (chartAt ℂ (m : Y) m) (r m)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((bgCoeff_continuousOn hψ (m : Y)).mono (hrt m))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (M ^ 2) * volume (closedBall (chartAt ℂ (m : Y) m) (r m)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_closedBall_lt_top (μ := (volume : Measure ℂ)) (x := chartAt ℂ (m : Y) m) (r := r m)).ne) ?_
  calc ∫⁻ z in ball (chartAt ℂ (m : Y) m) (r m), bgDensity ψ (m : Y) z ^ 2
      ≤ ∫⁻ _ in ball (chartAt ℂ (m : Y) m) (r m), ENNReal.ofReal (M ^ 2) := by
        refine setLIntegral_mono measurable_const fun z hz => ?_
        have hzt : z ∈ (chartAt ℂ (m : Y)).target := hrt m (ball_subset_closedBall hz)
        simp only [bgDensity, indicator_of_mem hzt]
        rw [← ENNReal.ofReal_pow (bgCoeff_pos hψ _ hzt).le]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (bgCoeff_pos hψ _ hzt).le ?_ 2)
        exact (le_abs_self _).trans (hM z (ball_subset_closedBall hz))
    _ = ENNReal.ofReal (M ^ 2) * volume (ball (chartAt ℂ (m : Y) m) (r m)) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (M ^ 2) * volume (closedBall (chartAt ℂ (m : Y) m) (r m)) := by
        gcongr; exact ball_subset_closedBall


omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- The weight `c · 1_O` of an open set is lower semicontinuous. -/
theorem lowerSemicontinuous_indicator_const {O : Set Y} (hO : IsOpen O) (c : ℝ≥0∞) :
    LowerSemicontinuous (O.indicator fun _ => c) :=
  lowerSemicontinuous_indicator_of_continuousOn hO fun _ _ => continuousAt_const

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Domination for `c · 1_O ds₀`**: `(c 1_O) σ ≤ c · bgInd O`. -/
theorem indicator_mul_bgDensity_le (O : Set Y) (c : ℝ≥0∞) {y : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) :
    (O.indicator (fun _ => c)) ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ c * bgInd ψ O y z := by
  by_cases hO : (chartAt ℂ y).symm z ∈ O
  · have : z ∈ chartTrace y O := ⟨hz, hO⟩
    rw [indicator_of_mem hO]
    simp only [bgInd, indicator_of_mem this, le_refl]
  · rw [indicator_of_notMem hO, zero_mul]; exact bot_le

/-- **The `N ds₀` on `O` term**: an open `O ⊇ E` around an area-null set with
`area(N · 1_O ds₀) ≤ η`. -/
theorem exists_open_const_bgInd_area_le (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {E : Set Y} (hE : IsAreaNull E)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ O : Set Y, IsOpen O ∧ E ⊆ O ∧
      densityArea (fun y z => c * bgInd ψ O y z) ≤ η := by
  have hε : η / c ^ 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη, by simp [hc]⟩
  obtain ⟨O, hO, hEO, harea⟩ := exists_open_bgInd_area_le hψ hP hE hε
  refine ⟨O, hO, hEO, ?_⟩
  rw [densityArea_const_mul_le (isDensityFamily_bgInd hψ hO) c ⟨x, P, hP⟩]
  calc c ^ 2 * densityArea (bgInd ψ O) ≤ c ^ 2 * (η / c ^ 2) := by gcongr
    _ ≤ η := ENNReal.mul_div_le

/-- **The `ε ds₀` term**: area `ε² area(ds₀)`. -/
theorem densityArea_const_bgDensity (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) (ε : ℝ≥0∞) :
    densityArea (fun y z => ε * bgDensity ψ y z) = ε ^ 2 * densityArea (bgDensity ψ) :=
  densityArea_const_mul_le (isDensityFamily_bgDensity hψ) ε ⟨x, P, hP⟩

/-- `ε ds₀` has area at most `η` for small `ε` (compact surface). -/
theorem exists_eps_bgDensity_area_le [CompactSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ densityArea (fun y z => ENNReal.ofReal ε * bgDensity ψ y z) ≤ η := by
  set A := densityArea (bgDensity ψ) with hA
  have hAt : A ≠ ⊤ := densityArea_bgDensity_ne_top hψ hP
  -- choose ε with ε² A ≤ η
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ * A ≤ η := by
    rcases eq_or_ne A 0 with h0 | h0
    · exact ⟨1, one_ne_zero, by rw [h0, mul_zero]; exact bot_le⟩
    · exact ⟨η / A, ENNReal.div_ne_zero.2 ⟨hη, hAt⟩, ENNReal.div_mul_cancel h0 hAt ▸ le_rfl⟩
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ^ 2 ≤ δ := by
    rcases eq_or_ne δ ⊤ with ht | ht
    · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
    · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ ht
      refine ⟨min 1 δ.toReal, lt_min one_pos hδr, ?_⟩
      have h : min 1 δ.toReal ^ 2 ≤ δ.toReal :=
        calc min 1 δ.toReal ^ 2 = min 1 δ.toReal * min 1 δ.toReal := sq _
          _ ≤ 1 * δ.toReal := mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min zero_le_one hδr.le) zero_le_one
          _ = δ.toReal := one_mul _
      rw [← ENNReal.ofReal_pow (le_min zero_le_one hδr.le)]
      exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  refine ⟨ε, hε, ?_⟩
  rw [densityArea_const_bgDensity hψ hP]
  exact (by gcongr : ENNReal.ofReal ε ^ 2 * A ≤ δ * A).trans hδη

/-- **The auxiliary density** (step 5): given a flow term (`exists_flowDensity_lift`), the maximum of
`ε ds₀`, `N 1_O ds₀` (`O ⊇ E` open), the null density of `E` and the flow term is an exact density
family of area `≤ 4η`, with a lower semicontinuous weight dominated by it, `≥ ε` everywhere,
`≥ N` on `O`, `= ∞` on `E` and `≥` the flow weight. -/
theorem exists_aux_density [CompactSpace Y] (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {E : Set Y} (hE : IsAreaNull E)
    {Nc : ℝ≥0∞} (hNc : Nc ≠ ⊤) {η : ℝ≥0∞} (hη : η ≠ 0)
    {ρf : Y → ℂ → ℝ≥0∞} {wf : Y → ℝ≥0∞} (hρf : IsDensityFamily ρf) (hρfe : IsExactDensityFamily ρf)
    (hρfa : densityArea ρf ≤ η) (hwf : LowerSemicontinuous wf)
    (hwfd : ∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
      wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) :
    ∃ (ε : ℝ) (O : Set Y) (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞),
      0 < ε ∧ IsOpen O ∧ E ⊆ O ∧
      IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧ densityArea ρ ≤ 4 * η ∧
      LowerSemicontinuous w ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ p, ENNReal.ofReal ε ≤ w p) ∧ (∀ p ∈ O, Nc ≤ w p) ∧ (∀ p ∈ E, w p = ⊤) ∧
      (∀ p, wf p ≤ w p) := by
  obtain ⟨ε, hε, hεa⟩ := exists_eps_bgDensity_area_le hψ hP hη
  obtain ⟨O, hO, hEO, hOa⟩ := exists_open_const_bgInd_area_le hψ hP hE hNc hη
  obtain ⟨U, hUo, hEU, hUd, hUa, hUw, hUtop⟩ := exists_nullDensity hψ hP hE hη
  set ρs : Fin 4 → Y → ℂ → ℝ≥0∞ := ![fun y z => ENNReal.ofReal ε * bgDensity ψ y z,
    fun y z => Nc * bgInd ψ O y z, nullDensity ψ U, ρf] with hρs
  set ws : Fin 4 → Y → ℝ≥0∞ := ![fun _ => ENNReal.ofReal ε, O.indicator fun _ => Nc,
    nullWeight U, wf] with hws
  have hd : ∀ i, IsDensityFamily (ρs i) := by
    intro i
    fin_cases i
    · exact (isDensityFamily_bgDensity hψ).const_mul _
    · exact (isDensityFamily_bgInd hψ hO).const_mul _
    · exact hUd
    · exact hρf
  have he : ∀ i, IsExactDensityFamily (ρs i) := by
    intro i
    fin_cases i
    · exact (isExactDensityFamily_bgDensity hψ).const_mul _
    · exact (isExactDensityFamily_bgInd hψ O).const_mul _
    · exact isExactDensityFamily_nullDensity hψ U
    · exact hρfe
  have hl : ∀ i, LowerSemicontinuous (ws i) := by
    intro i
    fin_cases i
    · exact lowerSemicontinuous_const
    · exact lowerSemicontinuous_indicator_const hO Nc
    · exact hUw
    · exact hwf
  have hdom : ∀ i (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
      ws i ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρs i y z := by
    intro i y z hz
    fin_cases i
    · exact le_rfl
    · exact indicator_mul_bgDensity_le O Nc hz
    · exact nullWeight_mul_le U hz
    · exact hwfd y z hz
  have ha : ∀ i, densityArea (ρs i) ≤ η := by
    intro i
    fin_cases i
    · exact hεa
    · exact hOa
    · exact hUa
    · exact hρfa
  obtain ⟨hD, hX, hL, hDom⟩ := aux_combine hd he hl hdom
  refine ⟨ε, O, fun y z => ⨆ i, ρs i y z, fun p => ⨆ i, ws i p, hε, hO, hEO, hD, hX,
    (densityArea_aux_le hd ⟨x, P, hP⟩ ha).trans (by simp), hL, hDom,
    fun p => le_iSup (fun i => ws i p) 0, fun p hp => ?_, fun p hp => ?_,
    fun p => le_iSup (fun i => ws i p) 3⟩
  · refine le_trans (le_of_eq ?_) (le_iSup (fun i => ws i p) 1)
    simp [hws, indicator_of_mem hp]
  · refine top_le_iff.1 (le_trans (le_of_eq ?_) (le_iSup (fun i => ws i p) 2))
    exact (hUtop p hp).symm

/-- **The density on the base for a given auxiliary cost** (ANSWER Q0012: the reference geometry on
the fixed base `Y`): the maximum of a cylinder density `ρc` (area `≤ b`) and the auxiliary density
(`exists_aux_density`, sized by `exists_eps_area`) is an exact density family of area
`≤ (√b + a)²` dominating `ρc`, with the auxiliary weight. The predicate `Flow` retains the geometric data of the chosen flow weight. -/
theorem exists_base_density_with_flow [CompactSpace Y] (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {E : Set Y} (hE : IsAreaNull E)
    {Nc : ℝ≥0∞} (hNc : Nc ≠ ⊤) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    {ρc : Y → ℂ → ℝ≥0∞} (hρc : IsDensityFamily ρc) (hρce : IsExactDensityFamily ρc)
    (hρca : densityArea ρc ≤ ENNReal.ofReal b)
    {Flow : (Y → ℝ≥0∞) → Prop}
    (hflow : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ (ρf : Y → ℂ → ℝ≥0∞) (wf : Y → ℝ≥0∞),
      IsDensityFamily ρf ∧ IsExactDensityFamily ρf ∧ densityArea ρf ≤ η ∧ LowerSemicontinuous wf ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) ∧ Flow wf) :
    ∃ (ε : ℝ) (O : Set Y) (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞),
      0 < ε ∧ IsOpen O ∧ E ⊆ O ∧
      IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧
      densityArea ρ ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) ∧ (∀ y z, ρc y z ≤ ρ y z) ∧
      LowerSemicontinuous w ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ p, ENNReal.ofReal ε ≤ w p) ∧ (∀ p ∈ O, Nc ≤ w p) ∧ (∀ p ∈ E, w p = ⊤) ∧
      (∃ wf, Flow wf ∧ ∀ p, wf p ≤ w p) := by
  obtain ⟨ε', hε'0, hε't, η, hη0, hbound⟩ := exists_eps_area hb ha
  have hη4 : η / 4 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη0, by norm_num⟩
  obtain ⟨ρf, wf, hρf, hρfe, hρfa, hwf, hwfd, hFlow⟩ := hflow (η / 4) hη4
  obtain ⟨ε, O, ρa, w, hε, hO, hEO, hρa, hρae, hρaa, hw, hwd, hwε, hwO, hwE, hwFlow⟩ :=
    exists_aux_density hψ hP hE hNc hη4 hρf hρfe hρfa hwf hwfd
  have hρaa' : densityArea ρa ≤ η := by
    refine hρaa.trans (le_of_eq ?_)
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  refine ⟨ε, O, fun y z => max (ρc y z) (ρa y z), w, hε, hO, hEO, ?_, ?_,
    densityArea_sup_le hρc hρa ⟨x, P, hP⟩ hε'0 hε't hbound hρca hρaa',
    fun y z => le_max_left _ _, hw, fun y z hz => (hwd y z hz).trans (le_max_right _ _), hwε,
    hwO, hwE, ⟨wf, hFlow, hwFlow⟩⟩
  · refine ⟨fun y => (hρc.1 y).max (hρa.1 y), fun y y' => ?_⟩
    filter_upwards [hρc.2 y y', hρa.2 y y'] with z h1 h2 hz hzy
    rw [h1 hz hzy, h2 hz hzy]
    exact (max_mul_of_nonneg _ _ (by simp)).symm
  · intro y y' z hz hzy
    show max (ρc y z) (ρa y z) = max (ρc y' _) (ρa y' _) * _
    rw [hρce y y' z hz hzy, hρae y y' z hz hzy]
    exact (max_mul_of_nonneg _ _ (by simp)).symm
/-- The base density and its auxiliary weight, with no extra flow data required. -/
theorem exists_base_density [CompactSpace Y] (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {E : Set Y} (hE : IsAreaNull E)
    {Nc : ℝ≥0∞} (hNc : Nc ≠ ⊤) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    {ρc : Y → ℂ → ℝ≥0∞} (hρc : IsDensityFamily ρc) (hρce : IsExactDensityFamily ρc)
    (hρca : densityArea ρc ≤ ENNReal.ofReal b)
    (hflow : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ (ρf : Y → ℂ → ℝ≥0∞) (wf : Y → ℝ≥0∞),
      IsDensityFamily ρf ∧ IsExactDensityFamily ρf ∧ densityArea ρf ≤ η ∧ LowerSemicontinuous wf ∧
      ∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) :
    ∃ (ε : ℝ) (O : Set Y) (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞),
      0 < ε ∧ IsOpen O ∧ E ⊆ O ∧
      IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧
      densityArea ρ ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) ∧ (∀ y z, ρc y z ≤ ρ y z) ∧
      LowerSemicontinuous w ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ p, ENNReal.ofReal ε ≤ w p) ∧ (∀ p ∈ O, Nc ≤ w p) ∧ (∀ p ∈ E, w p = ⊤) := by
  have hflow' : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ (ρf : Y → ℂ → ℝ≥0∞) (wf : Y → ℝ≥0∞),
      IsDensityFamily ρf ∧ IsExactDensityFamily ρf ∧ densityArea ρf ≤ η ∧ LowerSemicontinuous wf ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) ∧ True := by
    intro η hη
    obtain ⟨ρf, wf, hρf, hρfe, hρfa, hwf, hwfd⟩ := hflow η hη
    exact ⟨ρf, wf, hρf, hρfe, hρfa, hwf, hwfd, trivial⟩
  obtain ⟨ε, O, ρ, w, hε, hO, hEO, hρ, hρe, hρa, hρc', hw, hwd, hwε, hwO, hwE, -⟩ :=
    exists_base_density_with_flow hψ hP hE hNc hb ha hρc hρce hρca hflow'
  exact ⟨ε, O, ρ, w, hε, hO, hEO, hρ, hρe, hρa, hρc', hw, hwd, hwε, hwO, hwE⟩

/-- The area measure of a chart density, using a fixed measurable chart partition. -/
def chartDensityMeasure [MeasurableSpace Y] (ρ : Y → ℂ → ℝ≥0∞)
    (x : ℕ → Y) (P : ℕ → Set Y) : Measure Y :=
  Measure.sum fun i =>
    Measure.map (chartAt ℂ (x i)).symm
      (((volume : Measure ℂ).withDensity (fun z => ρ (x i) z ^ 2)).restrict
        (chartAt ℂ (x i) '' P i))

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- On measurable regions, the chart density measure is the chart-partition area sum. -/
theorem chartDensityMeasure_apply [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Y → ℂ → ℝ≥0∞) {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {W : Set Y} (hW : MeasurableSet W) :
    chartDensityMeasure ρ x P W =
      ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) z ^ 2 := by
  rw [chartDensityMeasure, Measure.sum_apply _ hW]
  congr 1
  funext i
  let e := chartAt ℂ (x i)
  have htarget : e '' P i ⊆ e.target := fun _ ⟨y, hy, he⟩ =>
    he ▸ e.map_source ((hP.1 i).1 hy)
  have hmeas : MeasurableSet (e '' P i) := (hP.1 i).2
  have hcont := e.continuousOn_symm.mono htarget
  have hae : AEMeasurable e.symm
      (((volume : Measure ℂ).withDensity (fun z => ρ (x i) z ^ 2)).restrict (e '' P i)) :=
    hcont.aemeasurable hmeas
  have hsub : Measurable (fun z : e '' P i => e.symm z) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  have hpre : MeasurableSet (e.symm ⁻¹' W ∩ e '' P i) := by
    have himage := (MeasurableEmbedding.subtype_coe hmeas).measurableSet_image.mpr (hsub hW)
    change MeasurableSet (Subtype.val '' (Subtype.val ⁻¹' (e.symm ⁻¹' W) : Set (e '' P i))) at himage
    simpa only [Subtype.image_preimage_coe, inter_comm] using himage
  have hset : e.symm ⁻¹' W ∩ e '' P i = e '' (P i ∩ W) := by
    ext z
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      exact ⟨y, ⟨hy, by simpa only [mem_preimage, e.left_inv ((hP.1 i).1 hy)] using hz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyW⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, e.left_inv ((hP.1 i).1 hy)] using hyW, ⟨y, hy, rfl⟩⟩
  rw [Measure.map_apply_of_aemeasurable hae hW, Measure.restrict_apply' hmeas,
    withDensity_apply _ hpre, hset]

/-- The total mass is the full density area. -/
theorem chartDensityMeasure_univ [MeasurableSpace Y] [BorelSpace Y]
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    chartDensityMeasure ρ x P univ = densityArea ρ := by
  rw [chartDensityMeasure_apply _ hP MeasurableSet.univ, densityArea_eq_tsum hρ hP]
  simp only [inter_univ]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- Countable subsets have zero area for every chart density. -/
theorem chartDensityMeasure_countable [T1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Y → ℂ → ℝ≥0∞) {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {W : Set Y} (hW : W.Countable) : chartDensityMeasure ρ x P W = 0 := by
  rw [chartDensityMeasure_apply _ hP hW.measurableSet]
  rw [show (∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) z ^ 2) =
      ∑' _ : ℕ, (0 : ℝ≥0∞) from tsum_congr fun i => ?_, tsum_zero]
  have hcount : (chartAt ℂ (x i) '' (P i ∩ W)).Countable := (hW.mono inter_subset_right).image _
  rw [Measure.restrict_eq_zero.2 (hcount.measure_zero volume), lintegral_zero_measure]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The area of a region is unchanged by deleting a countable subset. -/
theorem chartDensityMeasure_eq_of_countable_sdiff [T1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Y → ℂ → ℝ≥0∞) {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {V W : Set Y} (hVW : V ⊆ W) (hcount : (W \ V).Countable) :
    chartDensityMeasure ρ x P W = chartDensityMeasure ρ x P V := by
  have hset : W \ (W \ V) = V := by
    ext p
    constructor
    · intro hp
      by_contra h
      exact hp.2 ⟨hp.1, h⟩
    · exact fun hp => ⟨hVW hp, fun h => h.2 hp⟩
  calc
    _ = chartDensityMeasure ρ x P (W \ (W \ V)) :=
      (measure_sdiff_null (chartDensityMeasure_countable ρ hP hcount)).symm
    _ = _ := congrArg _ hset

/-- An open neighbourhood of the exterior can be chosen with arbitrarily small background
area inside the stretching locus. The background area of the exterior may be positive. -/
theorem exists_open_exterior_small_overlap [CompactSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {V : Set Y} (hV : IsOpen V) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ O : Set Y, IsOpen O ∧ Vᶜ ⊆ O ∧
      (∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ (O ∩ V)), bgDensity ψ (x i) z ^ 2) < η := by
  let μ := chartDensityMeasure (bgDensity ψ) x P
  have htotal : μ univ = densityArea (bgDensity ψ) := by
    rw [chartDensityMeasure_apply _ hP MeasurableSet.univ,
      densityArea_eq_tsum (isDensityFamily_bgDensity hψ) hP]
    simp
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [htotal]
    exact lt_top_iff_ne_top.mpr (densityArea_bgDensity_ne_top hψ hP)
  obtain ⟨O, hEO, hO, -, harea⟩ :=
    hV.isClosed_compl.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top μ Vᶜ) hη
  refine ⟨O, hO, hEO, ?_⟩
  rw [← chartDensityMeasure_apply _ hP (hO.inter hV).measurableSet]
  simpa only [sdiff_eq, compl_compl] using harea

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- A maximum of two densities costs at most the sum of their areas on each region. -/
theorem chartDensityMeasure_max_apply_le [MeasurableSpace Y] [BorelSpace Y]
    {ρ σ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {W : Set Y} (hW : MeasurableSet W) :
    chartDensityMeasure (fun y z => max (ρ y z) (σ y z)) x P W ≤
      chartDensityMeasure ρ x P W + chartDensityMeasure σ x P W := by
  rw [chartDensityMeasure_apply _ hP hW, chartDensityMeasure_apply _ hP hW,
    chartDensityMeasure_apply _ hP hW, ← tsum_add]
  refine tsum_le_tsum fun i => ?_
  rw [← lintegral_add_left ((hρ.1 (x i)).pow_const 2)]
  refine lintegral_mono fun z => ?_
  rcases le_total (ρ (x i) z) (σ (x i) z) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left bot_le
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right bot_le

/-- The area of a constant multiple of the background density supported on an open set. -/
theorem chartDensityMeasure_const_bgInd_apply [MeasurableSpace Y] [BorelSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {O W : Set Y} (hO : IsOpen O) (hW : MeasurableSet W) (N : ℝ≥0∞) :
    chartDensityMeasure (fun y z => N * bgInd ψ O y z) x P W =
      N ^ 2 * chartDensityMeasure (bgDensity ψ) x P (O ∩ W) := by
  rw [chartDensityMeasure_apply _ hP hW, chartDensityMeasure_apply _ hP (hO.measurableSet.inter hW),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← lintegral_const_mul _ (((isDensityFamily_bgDensity hψ).1 (x i)).pow_const 2)]
  let e := chartAt ℂ (x i)
  have hset : chartTrace (x i) O ∩ e '' (P i ∩ W) = e '' (P i ∩ (O ∩ W)) := by
    ext z
    constructor
    · rintro ⟨hz, y, ⟨hyP, hyW⟩, rfl⟩
      have hyO := hz.2
      change e.symm (e y) ∈ O at hyO
      rw [e.left_inv ((hP.1 i).1 hyP)] at hyO
      exact ⟨y, ⟨hyP, hyO, hyW⟩, rfl⟩
    · rintro ⟨y, ⟨hyP, hyO, hyW⟩, rfl⟩
      have hsrc := (hP.1 i).1 hyP
      refine ⟨⟨e.map_source hsrc, ?_⟩, ⟨y, ⟨hyP, hyW⟩, rfl⟩⟩
      change e.symm (e y) ∈ O
      rwa [e.left_inv hsrc]
  have htrace := (isOpen_chartTrace (x i) hO).measurableSet
  rw [← hset, ← Measure.restrict_restrict htrace, ← lintegral_indicator htrace]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ chartTrace (x i) O <;>
    simp [bgInd, hz, mul_pow]

/-- Add the exterior's background length penalty to a density with room in its stretching-locus
budget, keeping the two regional areas separate. -/
theorem exists_density_with_exterior_penalty [CompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {V : Set Y} (hV : IsOpen V) {N η Q : ℝ≥0∞}
    (hN : N ≠ 0) (hNt : N ≠ ⊤) (hη : η ≠ 0)
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (hρe : IsExactDensityFamily ρ)
    (hVarea : chartDensityMeasure ρ x P V + η ≤ Q)
    (hEarea : chartDensityMeasure ρ x P Vᶜ ≠ ⊤)
    {w : Y → ℝ≥0∞} (hw : LowerSemicontinuous w)
    (hdom : ∀ y z, z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) :
    ∃ (O : Set Y) (ρ' : Y → ℂ → ℝ≥0∞) (w' : Y → ℝ≥0∞) (C : ℝ),
      IsOpen O ∧ Vᶜ ⊆ O ∧ IsDensityFamily ρ' ∧ IsExactDensityFamily ρ' ∧
      (∀ y z, ρ y z ≤ ρ' y z) ∧ LowerSemicontinuous w' ∧
      (∀ p, w p ≤ w' p) ∧ (∀ p ∈ O, N ≤ w' p) ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        w' ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ' y z) ∧
      chartDensityMeasure ρ' x P V ≤ Q ∧ 0 ≤ C ∧
      chartDensityMeasure ρ' x P Vᶜ ≤ ENNReal.ofReal C := by
  have hN2 : N ^ 2 ≠ ⊤ := by finiteness
  have hdiv : η / N ^ 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη, hN2⟩
  obtain ⟨O, hO, hEO, hsmall⟩ := exists_open_exterior_small_overlap hψ hP hV hdiv
  let ρO : Y → ℂ → ℝ≥0∞ := fun y z => N * bgInd ψ O y z
  let wO : Y → ℝ≥0∞ := O.indicator fun _ => N
  let μ := chartDensityMeasure (bgDensity ψ) x P
  let C₀ := chartDensityMeasure ρ x P Vᶜ + N ^ 2 * μ univ
  have hμ : μ univ ≠ ⊤ := by
    rw [chartDensityMeasure_apply _ hP MeasurableSet.univ]
    simp only [inter_univ]
    rw [← densityArea_eq_tsum (isDensityFamily_bgDensity hψ) hP]
    exact densityArea_bgDensity_ne_top hψ hP
  have hC : C₀ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hEarea, ENNReal.mul_ne_top hN2 hμ⟩
  have hρO : IsDensityFamily ρO := (isDensityFamily_bgInd hψ hO).const_mul _
  have hρOe : IsExactDensityFamily ρO := (isExactDensityFamily_bgInd hψ O).const_mul _
  refine ⟨O, fun y z => max (ρ y z) (ρO y z), fun p => max (w p) (wO p), C₀.toReal,
    hO, hEO, ?_, ?_, fun _ _ => le_max_left _ _,
    hw.sup (lowerSemicontinuous_indicator_const hO N), fun _ => le_max_left _ _,
    ?_, ?_, ?_, ENNReal.toReal_nonneg, ?_⟩
  · refine ⟨fun y => (hρ.1 y).max (hρO.1 y), fun y y' => ?_⟩
    filter_upwards [hρ.2 y y', hρO.2 y y'] with z h1 h2 hz hzy
    rw [h1 hz hzy, h2 hz hzy, max_mul_of_nonneg _ _ (by simp)]
  · intro y y' z hz hzy
    show max (ρ y z) (ρO y z) = max (ρ y' _) (ρO y' _) * _
    rw [hρe y y' z hz hzy, hρOe y y' z hz hzy, max_mul_of_nonneg _ _ (by simp)]
  · intro p hp
    change N ≤ max (w p) (O.indicator (fun _ => N) p)
    rw [indicator_of_mem hp]
    exact le_max_right _ _
  · intro y z hz
    rw [max_mul_of_nonneg _ _ (by simp)]
    exact max_le_max (hdom y z hz) (indicator_mul_bgDensity_le O N hz)
  · refine (chartDensityMeasure_max_apply_le hρ hP hV.measurableSet).trans (le_trans ?_ hVarea)
    refine add_le_add le_rfl ?_
    change chartDensityMeasure (fun y z => N * bgInd ψ O y z) x P V ≤ η
    rw [chartDensityMeasure_const_bgInd_apply hψ hP hO hV.measurableSet,
      chartDensityMeasure_apply _ hP (hO.inter hV).measurableSet]
    calc N ^ 2 * (∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ (O ∩ V)), bgDensity ψ (x i) z ^ 2)
        ≤ N ^ 2 * (η / N ^ 2) := by gcongr
      _ = η := ENNReal.mul_div_cancel (pow_ne_zero _ hN) hN2
  · rw [ENNReal.ofReal_toReal hC]
    refine (chartDensityMeasure_max_apply_le hρ hP hV.isClosed_compl.measurableSet).trans ?_
    change chartDensityMeasure ρ x P Vᶜ + chartDensityMeasure ρO x P Vᶜ ≤ C₀
    rw [show ρO = (fun y z => N * bgInd ψ O y z) from rfl,
      chartDensityMeasure_const_bgInd_apply hψ hP hO hV.isClosed_compl.measurableSet]
    exact add_le_add le_rfl (mul_le_mul_right (measure_mono (subset_univ (O ∩ Vᶜ))) _)

/-- The base density for short-loop testing, with a separate budget on the exterior and
the flow data kept for the mixed case. -/
theorem exists_base_density_regions [CompactSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {E V : Set Y}
    (hE : IsAreaNull E) (hV : IsOpen V)
    {N : ℝ≥0∞} (hN : N ≠ 0) (hNt : N ≠ ⊤) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    {ρc : Y → ℂ → ℝ≥0∞} (hρc : IsDensityFamily ρc) (hρce : IsExactDensityFamily ρc)
    (hρca : densityArea ρc ≤ ENNReal.ofReal b)
    {Flow : (Y → ℝ≥0∞) → Prop}
    (hflow : ∀ η : ℝ≥0∞, η ≠ 0 → ∃ (ρf : Y → ℂ → ℝ≥0∞) (wf : Y → ℝ≥0∞),
      IsDensityFamily ρf ∧ IsExactDensityFamily ρf ∧ densityArea ρf ≤ η ∧ LowerSemicontinuous wf ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) ∧ Flow wf) :
    ∃ (ε : ℝ) (O : Set Y) (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞) (C : ℝ),
      0 < ε ∧ IsOpen O ∧ Vᶜ ⊆ O ∧ IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧
      (∀ y z, ρc y z ≤ ρ y z) ∧ LowerSemicontinuous w ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ p, ENNReal.ofReal ε ≤ w p) ∧ (∀ p ∈ O, N ≤ w p) ∧ (∀ p ∈ E, w p = ⊤) ∧
      (∃ wf, Flow wf ∧ ∀ p, wf p ≤ w p) ∧
      chartDensityMeasure ρ x P V ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) ∧
      0 ≤ C ∧ chartDensityMeasure ρ x P Vᶜ ≤ ENNReal.ofReal C := by
  let q := (Real.sqrt b + a / 2) ^ 2
  let Q := (Real.sqrt b + a) ^ 2
  have hqlt : q < Q := by
    have hroot := Real.sqrt_nonneg b
    dsimp [q, Q]
    gcongr
    linarith
  obtain ⟨ε, O₀, ρ, w, hε, hO₀, hEO₀, hρ, hρe, hρa, hρle, hw, hwd, hwε, hwO₀, hwE,
    wf, hFlow, hwf⟩ :=
    exists_base_density_with_flow hψ hP hE (Nc := 0) (by simp) hb (half_pos ha)
      hρc hρce hρca hflow
  have hupper (W : Set Y) : chartDensityMeasure ρ x P W ≤ ENNReal.ofReal q :=
    (measure_mono (subset_univ W)).trans (by rwa [chartDensityMeasure_univ hρ hP])
  have hbudget : chartDensityMeasure ρ x P V + ENNReal.ofReal (Q - q) ≤ ENNReal.ofReal Q := by
    calc
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal (Q - q) := add_le_add (hupper V) le_rfl
      _ = ENNReal.ofReal Q := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sub_nonneg.mpr hqlt.le), add_sub_cancel]
  obtain ⟨O, ρ', w', C, hO, hVO, hρ', hρe', hρle', hw', hwle, hwO, hwd', hVa, hC, hEa⟩ :=
    exists_density_with_exterior_penalty hψ hP hV hN hNt
      (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hqlt)) hρ hρe hbudget
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper Vᶜ)) hw hwd
  exact ⟨ε, O, ρ', w', C, hε, hO, hVO, hρ', hρe', fun y z => (hρle y z).trans (hρle' y z),
    hw', hwd', fun p => (hwε p).trans (hwle p), hwO,
    fun p hp => top_le_iff.mp ((hwE p hp).ge.trans (hwle p)),
    ⟨wf, hFlow, fun p => (hwf p).trans (hwle p)⟩, hVa, hC, hEa⟩

end Thurston
