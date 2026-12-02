module

public import Thurston.Teichmuller.PullbackQuadDiff
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! # Infinite area of a pulled-back differential over infinitely many sheets (strict decrease, SD4)

Let `r = c · G^* q` on an open `V ⊆ Y` with `c > 0` (the output of SD3), and `q ≠ 0` on the
connected surface `X`. Suppose that for every `m` there are `m` pairwise disjoint open sheets
`Ω_i ⊆ V`, each mapped injectively onto one fixed nonempty open `D ⊆ X` by `G`.

* `quadDiffNorm_eq_top_of_sheets`: then `‖r‖ = ∞`.
  - **Proof.** Each sheet has `r`-area `c · a`, where `a > 0` is the `q`-area of `D`
    (`lintegral_sheet`). This follows by change of variables (`lintegral_pbQD_eq`) and chart
    change on `X`, over a countable decomposition of the sheet into chart pieces.
  - The `r`-area of any disjoint family of chart pieces is at most `‖r‖`
    (`tsum_lintegral_le_quadDiffNorm`). Chart partitions are compared on the common refinement.
  - Hence `m c a ≤ ‖r‖` for every `m`.
-/

universe u v

open Set Filter Function Complex MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ComplexConjugate ENNReal

noncomputable section

namespace Thurston

section Charted

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Measurability of chart images passes between charts. -/
theorem measurableSet_chart_image_of {x y : X} {A : Set X} (hAx : A ⊆ (chartAt ℂ x).source)
    (hAy : A ⊆ (chartAt ℂ y).source) (hm : MeasurableSet (chartAt ℂ x '' A)) :
    MeasurableSet (chartAt ℂ y '' A) := by
  have himg : (chartAt ℂ y ∘ (chartAt ℂ x).symm) '' (chartAt ℂ x '' A) = chartAt ℂ y '' A := by
    rw [← image_comp]
    refine image_congr fun a ha => ?_
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (hAx ha)]
  rw [← himg]
  refine hm.image_of_continuousOn_injOn ?_ ?_
  · refine (chartAt ℂ y).continuousOn.comp ((chartAt ℂ x).continuousOn_symm.mono ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩; exact (chartAt ℂ x).map_source (hAx ha)
    · rintro _ ⟨a, ha, rfl⟩
      simp only [mem_preimage, (chartAt ℂ x).left_inv (hAx ha)]
      exact hAy ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv (hAx ha),
      (chartAt ℂ x).left_inv (hAx hb)] at h
    rw [(chartAt ℂ y).injOn (hAy ha) (hAy hb) h]

end Charted

section Area

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- **Disjoint chart pieces carry at most the total area.** -/
theorem tsum_lintegral_le_quadDiffNorm {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {ι : Type*}
    [Countable ι] {Q : ι → Set Y} {p : ι → Y} (hQd : Pairwise (Disjoint on Q))
    (hQs : ∀ n, Q n ⊆ (chartAt ℂ (p n)).source)
    (hQm : ∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) :
    ∑' n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖ ≤ quadDiffNorm r := by
  unfold quadDiffNorm surfaceIntegral
  refine le_iInf fun x => le_iInf fun P => le_iInf fun hP => ?_
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  simp only [one_mul]
  have hm1 : ∀ n j, MeasurableSet (chartAt ℂ (p n) '' (Q n ∩ P j)) := fun n j =>
    s26v_a_measurableSet_inter (p n) (x j) (hQs n) (hPsm j).1 (hQm n) (hPsm j).2
  have hm2 : ∀ n j, MeasurableSet (chartAt ℂ (x j) '' (P j ∩ Q n)) := fun n j =>
    s26v_a_measurableSet_inter (x j) (p n) (hPsm j).1 (hQs n) (hPsm j).2 (hQm n)
  -- step 1: split each piece along the partition
  have step1 : ∀ n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖ =
      ∑' j, ∫⁻ z in chartAt ℂ (p n) '' (Q n ∩ P j), ENNReal.ofReal ‖r (p n) z‖ := by
    intro n
    have hU : chartAt ℂ (p n) '' Q n = ⋃ j, chartAt ℂ (p n) '' (Q n ∩ P j) := by
      rw [← image_iUnion, ← inter_iUnion, hPc, inter_univ]
    rw [hU, lintegral_iUnion (hm1 n)]
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := (chartAt ℂ (p n)).injOn (hQs n hb.1) (hQs n ha.1) hab
    subst this
    exact Set.disjoint_left.1 (hPd hij) ha.2 hb.2
  -- step 2: chart change
  have step2 : ∀ n j, ∫⁻ z in chartAt ℂ (p n) '' (Q n ∩ P j), ENNReal.ofReal ‖r (p n) z‖ =
      ∫⁻ z in chartAt ℂ (x j) '' (P j ∩ Q n), ENNReal.ofReal ‖r (x j) z‖ := by
    intro n j
    have h := s26v_a_lintegral_chart_change hr (fun _ => 1) (p n) (x j) (A := Q n ∩ P j)
      (inter_subset_left.trans (hQs n)) (inter_subset_right.trans (hPsm j).1) (hm1 n j)
    simp only [one_mul] at h
    rw [← h, inter_comm]
  -- step 3: reassemble along each partition piece
  have step3 : ∀ j, ∑' n, ∫⁻ z in chartAt ℂ (x j) '' (P j ∩ Q n), ENNReal.ofReal ‖r (x j) z‖ ≤
      ∫⁻ z in chartAt ℂ (x j) '' P j, ENNReal.ofReal ‖r (x j) z‖ := by
    intro j
    rw [← lintegral_iUnion (fun n => hm2 n j)]
    · refine lintegral_mono_set ?_
      rw [← image_iUnion]
      exact image_mono (iUnion_subset fun n => inter_subset_left)
    · intro n n' hnn'
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have := (chartAt ℂ (x j)).injOn ((hPsm j).1 hb.1) ((hPsm j).1 ha.1) hab
      subst this
      exact Set.disjoint_left.1 (hQd hnn') ha.2 hb.2
  calc ∑' n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖
      = ∑' n, ∑' j, ∫⁻ z in chartAt ℂ (x j) '' (P j ∩ Q n), ENNReal.ofReal ‖r (x j) z‖ := by
        refine tsum_congr fun n => ?_
        rw [step1 n]
        exact tsum_congr fun j => step2 n j
    _ = ∑' j, ∑' n, ∫⁻ z in chartAt ℂ (x j) '' (P j ∩ Q n), ENNReal.ofReal ‖r (x j) z‖ :=
        ENNReal.tsum_comm
    _ ≤ ∑' j, ∫⁻ z in chartAt ℂ (x j) '' P j, ENNReal.ofReal ‖r (x j) z‖ :=
        ENNReal.tsum_le_tsum step3

/-- **Change of variables for the pullback.** -/
theorem lintegral_pbQD_eq {q : X → ℂ → ℂ} {G : Y → X} {V : Set Y}
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) (hV : IsOpen V) (hGc : ContinuousOn G V)
    {p : Y} {s : Set ℂ} (hs : MeasurableSet s) (hsD : s ⊆ pbDom G V p)
    (hinj : InjOn (pbLocal G p) s) :
    ∫⁻ z in s, ENNReal.ofReal ‖pbQD q G p z‖ =
      ∫⁻ w in pbLocal G p '' s, ENNReal.ofReal ‖q (G p) w‖ := by
  have hd : ∀ z ∈ s, DifferentiableAt ℂ (pbLocal G p) z := fun z hz =>
    (differentiableOn_pbLocal hGd p).differentiableAt ((isOpen_pbDom hV hGc p).mem_nhds (hsD hz))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun z hz => ?_
  have hdz := hd z hz
  have hdet : (fderiv ℝ (pbLocal G p) z).det = ‖deriv (pbLocal G p) z‖ ^ 2 := by
    have e := det_fderiv_eq_jacobian (hdz.restrictScalars ℝ)
    rw [show (fderiv ℝ (pbLocal G p) z).det =
        LinearMap.det (fderiv ℝ (pbLocal G p) z : ℂ →ₗ[ℝ] ℂ) from rfl, e,
      jacobian, dz_eq_deriv hdz, (cauchyRiemann_iff.1 hdz).2, norm_zero]
    ring
  rw [hdet, abs_of_nonneg (by positivity), pbQD, norm_mul, norm_pow,
    ENNReal.ofReal_mul (norm_nonneg _)]
  ring

/-- **The area of one sheet.** -/
theorem lintegral_sheet [SecondCountableTopology Y] {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {c : ℝ} (hc : 0 ≤ c)
    (hrc : ∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = c * pbQD q G p z) {Ω : Set Y} (hΩo : IsOpen Ω)
    (hΩne : Ω.Nonempty) (hΩV : Ω ⊆ V) (hΩi : InjOn G Ω) {y₀ : X}
    (hΩy : G '' Ω ⊆ (chartAt ℂ y₀).source) :
    ∃ (Q : ℕ → Set Y) (p : ℕ → Y), Pairwise (Disjoint on Q) ∧
      (∀ n, Q n ⊆ (chartAt ℂ (p n)).source) ∧ (∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) ∧
      (⋃ n, Q n) = Ω ∧
      ∑' n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖ =
        ENNReal.ofReal c * ∫⁻ w in chartAt ℂ y₀ '' (G '' Ω), ENNReal.ofReal ‖q y₀ w‖ := by
  classical
  -- a countable cover of `Ω` by chart pieces
  set O : Ω → Set Y := fun t =>
    (chartAt ℂ (t : Y)).source ∩ (Ω ∩ G ⁻¹' (chartAt ℂ (G t)).source) with hO
  have hOo : ∀ t, IsOpen (O t) := fun t =>
    (chartAt ℂ (t : Y)).open_source.inter
      ((hGc.mono hΩV).isOpen_inter_preimage hΩo (chartAt ℂ (G t)).open_source)
  have hOU : (⋃ t, O t) = Ω := by
    refine Subset.antisymm (iUnion_subset fun t => fun y hy => hy.2.1) fun y hy => ?_
    exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_chart_source ℂ y, hy, mem_chart_source ℂ (G y)⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hΩne
    rw [← hOU, ← hTU] at hy
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 hy
    exact ⟨t, ht⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  set W : ℕ → Set Y := fun n => O (f n) with hW
  have hWo : ∀ n, IsOpen (W n) := fun n => hOo _
  have hWU : (⋃ n, W n) = Ω := by
    rw [← hOU, ← hTU, hf]
    ext y
    simp only [mem_iUnion, mem_range, exists_prop]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨f n, ⟨n, rfl⟩, hn⟩
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩; exact ⟨n, hn⟩
  set p : ℕ → Y := fun n => (f n : Y) with hp
  have hWs : ∀ n, W n ⊆ (chartAt ℂ (p n)).source := fun n y hy => hy.1
  refine ⟨disjointed W, p, disjoint_disjointed W, fun n => (disjointed_subset W n).trans (hWs n),
    fun n => ?_, by rw [iUnion_disjointed, hWU], ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact s26_measurableSet_chart_image (p n) W hWo n (hWs n)
  -- the area of each piece
  set Q := disjointed W with hQ
  have hQW : ∀ n, Q n ⊆ W n := disjointed_subset W
  have hQΩ : ∀ n, Q n ⊆ Ω := fun n y hy => (hQW n hy).2.1
  have hQm : ∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n) := fun n => by
    rw [hQ, disjointed_eq_inter_compl]
    exact s26_measurableSet_chart_image (p n) W hWo n (hWs n)
  have hpiece : ∀ n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖ =
      ENNReal.ofReal c * ∫⁻ w in chartAt ℂ y₀ '' (G '' Q n), ENNReal.ofReal ‖q y₀ w‖ := by
    intro n
    set s := chartAt ℂ (p n) '' Q n with hs
    have hsD : s ⊆ pbDom G V (p n) := by
      rintro _ ⟨y, hy, rfl⟩
      exact chart_mem_pbDom (hQW n hy).1 (hΩV (hQΩ n hy)) (hQW n hy).2.2
    have hpV : p n ∈ V := hΩV (f n).2
    -- `r = c · G^* q`
    have e1 : ∫⁻ z in s, ENNReal.ofReal ‖r (p n) z‖ =
        ENNReal.ofReal c * ∫⁻ z in s, ENNReal.ofReal ‖pbQD q G (p n) z‖ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (hQm n) fun z hz => ?_
      rw [hrc _ hpV z (hsD hz), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
        ENNReal.ofReal_mul hc]
    -- the image of `s`
    have himg : pbLocal G (p n) '' s = chartAt ℂ (G (p n)) '' (G '' Q n) := by
      rw [hs, ← image_comp, ← image_comp]
      refine image_congr fun y hy => ?_
      simp only [pbLocal, Function.comp_apply, (chartAt ℂ (p n)).left_inv (hQW n hy).1]
    have hinj : InjOn (pbLocal G (p n)) s := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      simp only [pbLocal, Function.comp_apply, (chartAt ℂ (p n)).left_inv (hQW n ha).1,
        (chartAt ℂ (p n)).left_inv (hQW n hb).1] at h
      have h1 := (chartAt ℂ (G (p n))).injOn (hQW n ha).2.2 (hQW n hb).2.2 h
      rw [hΩi (hQΩ n ha) (hQΩ n hb) h1]
    have hsm : MeasurableSet s := hQm n
    have hcont : ContinuousOn (pbLocal G (p n)) s :=
      ((differentiableOn_pbLocal hGd (p n)).mono hsD).continuousOn
    have hAm : MeasurableSet (chartAt ℂ (G (p n)) '' (G '' Q n)) := by
      rw [← himg]; exact hsm.image_of_continuousOn_injOn hcont hinj
    have e2 := lintegral_pbQD_eq (q := q) hGd hV hGc hsm hsD hinj
    have e3 := s26v_a_lintegral_chart_change hq (fun _ => 1) (G (p n)) y₀ (A := G '' Q n)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hQW n hy).2.2)
      (fun _ hy => hΩy (image_mono (hQΩ n) hy)) hAm
    simp only [one_mul] at e3
    rw [e1, e2, himg, e3]
  have hAm' : ∀ n, MeasurableSet (chartAt ℂ y₀ '' (G '' Q n)) := fun n => by
    have hs : MeasurableSet (chartAt ℂ (p n) '' Q n) := hQm n
    have himg : (chartAt ℂ y₀ ∘ G ∘ (chartAt ℂ (p n)).symm) '' (chartAt ℂ (p n) '' Q n) =
        chartAt ℂ y₀ '' (G '' Q n) := by
      rw [← image_comp, ← image_comp]
      refine image_congr fun y hy => ?_
      simp only [Function.comp_apply, (chartAt ℂ (p n)).left_inv (hQW n hy).1]
    rw [← himg]
    have hpre : MapsTo (chartAt ℂ (p n)).symm (chartAt ℂ (p n) '' Q n) (Q n) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [(chartAt ℂ (p n)).left_inv (hQW n hy).1]; exact hy
    refine hs.image_of_continuousOn_injOn ?_ ?_
    · refine ContinuousOn.comp (t := G '' Q n) ?_ ?_ ?_
      · exact (chartAt ℂ y₀).continuousOn.mono fun _ hy => hΩy (image_mono (hQΩ n) hy)
      · refine ContinuousOn.comp (t := Q n) ((hGc.mono hΩV).mono (hQΩ n)) ?_ hpre
        refine (chartAt ℂ (p n)).continuousOn_symm.mono ?_
        rintro _ ⟨y, hy, rfl⟩; exact (chartAt ℂ (p n)).map_source (hQW n hy).1
      · intro z hz; exact mem_image_of_mem G (hpre hz)
    · intro z₁ h₁ z₂ h₂ h
      have m1 := hpre h₁
      have m2 := hpre h₂
      have e1 := (chartAt ℂ y₀).injOn (hΩy (mem_image_of_mem G (hQΩ n m1)))
        (hΩy (mem_image_of_mem G (hQΩ n m2))) h
      have e2 := hΩi (hQΩ n m1) (hQΩ n m2) e1
      obtain ⟨a, ha, rfl⟩ := h₁
      obtain ⟨b, hb, rfl⟩ := h₂
      simp only [(chartAt ℂ (p n)).left_inv (hQW n ha).1,
        (chartAt ℂ (p n)).left_inv (hQW n hb).1] at e2
      rw [e2]
  rw [tsum_congr hpiece, ENNReal.tsum_mul_left, ← lintegral_iUnion hAm']
  · congr 2
    rw [← image_iUnion, ← image_iUnion, hQ, iUnion_disjointed, hWU]
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, hab⟩
    have h1 := (chartAt ℂ y₀).injOn (hΩy (mem_image_of_mem G (hQΩ j hb)))
      (hΩy (mem_image_of_mem G (hQΩ i ha))) hab
    have h2 := hΩi (hQΩ j hb) (hQΩ i ha) h1
    subst h2
    exact Set.disjoint_left.1 (disjoint_disjointed W hij) ha hb

/-- The `q`-area of a nonempty open set inside a chart is positive. -/
theorem lintegral_pos_of_isOpen [T2Space X] [ConnectedSpace X] {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hq0 : q ≠ 0) {D : Set X} (hDo : IsOpen D) (hDne : D.Nonempty)
    {y₀ : X} (hDy : D ⊆ (chartAt ℂ y₀).source) :
    0 < ∫⁻ w in chartAt ℂ y₀ '' D, ENNReal.ofReal ‖q y₀ w‖ := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  set U := chartAt ℂ y₀ '' D with hU
  have hUo : IsOpen U := (chartAt ℂ y₀).isOpen_image_of_subset_source hDo hDy
  have hUt : U ⊆ (chartAt ℂ y₀).target := by
    rintro _ ⟨y, hy, rfl⟩; exact (chartAt ℂ y₀).map_source (hDy hy)
  have hqc : ContinuousOn (q y₀) U := ((hq'.2 y₀).mono hUt).continuousOn
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hmeas : AEMeasurable (fun w => ENNReal.ofReal ‖q y₀ w‖) (volume.restrict U) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hqc.norm).aemeasurable hUo.measurableSet
  have hae := (lintegral_eq_zero_iff' hmeas).1 h0
  have hae' : q y₀ =ᵐ[volume.restrict U] fun _ => (0 : ℂ) := by
    filter_upwards [hae] with w hw
    simpa using hw
  have heq : EqOn (q y₀) (fun _ => (0 : ℂ)) U :=
    Measure.eqOn_open_of_ae_eq hae' hUo hqc continuousOn_const
  obtain ⟨y, hy⟩ := hDne
  set w₀ := chartAt ℂ y₀ y with hw₀
  have hw₀U : w₀ ∈ U := ⟨y, hy, rfl⟩
  have hfr : ∃ᶠ x in 𝓝 ((chartAt ℂ y₀).symm w₀), IsRegularPoint q x :=
    s26u_frequently_regular hq hq0 _
  have hne := s26u_eventually_ne_zero hq y₀ (hUt hw₀U) hfr
  obtain ⟨w, hw1, hw2⟩ := (hne.and (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hw₀U))).exists
  exact hw1 (heq hw2)

/-- **SD4: infinitely many sheets force infinite area.** -/
theorem quadDiffNorm_eq_top_of_sheets [T2Space X] [ConnectedSpace X] [SecondCountableTopology Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hq0 : q ≠ 0) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {c : ℝ} (hc : 0 < c)
    (hrc : ∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = c * pbQD q G p z) {D : Set X} (hDo : IsOpen D)
    (hDne : D.Nonempty) {y₀ : X} (hDy : D ⊆ (chartAt ℂ y₀).source)
    (hsheets : ∀ m : ℕ, ∃ Ω : Fin m → Set Y,
      (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ V ∧ InjOn G (Ω i) ∧ G '' Ω i = D) ∧ Pairwise (Disjoint on Ω)) :
    quadDiffNorm r = ⊤ := by
  set a := ∫⁻ w in chartAt ℂ y₀ '' D, ENNReal.ofReal ‖q y₀ w‖ with ha
  have ha0 : 0 < a := lintegral_pos_of_isOpen hq hq0 hDo hDne hDy
  have hb : ENNReal.ofReal c * a ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' ha0.ne'
  have hbound : ∀ m : ℕ, (m : ℝ≥0∞) * (ENNReal.ofReal c * a) ≤ quadDiffNorm r := by
    intro m
    obtain ⟨Ω, hΩ, hΩd⟩ := hsheets m
    have hsheet : ∀ i : Fin m, ∃ (Q : ℕ → Set Y) (p : ℕ → Y), Pairwise (Disjoint on Q) ∧
        (∀ n, Q n ⊆ (chartAt ℂ (p n)).source) ∧
        (∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) ∧ (⋃ n, Q n) = Ω i ∧
        ∑' n, ∫⁻ z in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖r (p n) z‖ =
          ENNReal.ofReal c * a := by
      intro i
      obtain ⟨hio, hiV, hii, hiD⟩ := hΩ i
      have hne : (Ω i).Nonempty := by
        obtain ⟨y, hy⟩ := hDne
        rw [← hiD] at hy
        obtain ⟨x, hx, -⟩ := hy
        exact ⟨x, hx⟩
      have := lintegral_sheet hq hV hGc hGd hc.le hrc hio hne hiV hii (y₀ := y₀)
        (by rw [hiD]; exact hDy)
      rwa [hiD] at this
    choose Q p hQd hQs hQm hQU hQa using hsheet
    have hdisj : Pairwise (Disjoint on fun k : Fin m × ℕ => Q k.1 k.2) := by
      rintro ⟨i, n⟩ ⟨j, n'⟩ hne
      by_cases hij : i = j
      · subst hij
        have hn : n ≠ n' := fun h => hne (by rw [h])
        exact hQd i hn
      · refine (hΩd hij).mono ?_ ?_
        · rw [← hQU i]; exact subset_iUnion (Q i) n
        · rw [← hQU j]; exact subset_iUnion (Q j) n'
    have hle := tsum_lintegral_le_quadDiffNorm hr (ι := Fin m × ℕ)
      (Q := fun k => Q k.1 k.2) (p := fun k => p k.1 k.2) hdisj (fun k => hQs k.1 k.2)
      (fun k => hQm k.1 k.2)
    rw [ENNReal.tsum_prod', tsum_fintype] at hle
    simp only [hQa, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact hle
  by_contra htop
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hb htop
  exact absurd (hbound m) (not_le.2 hm)

/-- **SD4**, with the sheets over an arbitrary nonempty open set. -/
theorem quadDiffNorm_eq_top_of_sheets' [T2Space X] [ConnectedSpace X] [SecondCountableTopology Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hq0 : q ≠ 0) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {c : ℝ} (hc : 0 < c)
    (hrc : ∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = c * pbQD q G p z) {D : Set X} (hDo : IsOpen D)
    (hDne : D.Nonempty)
    (hsheets : ∀ m : ℕ, ∃ Ω : Fin m → Set Y,
      (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ V ∧ InjOn G (Ω i) ∧ G '' Ω i = D) ∧ Pairwise (Disjoint on Ω)) :
    quadDiffNorm r = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hDne
  set D' := D ∩ (chartAt ℂ y₀).source with hD'
  refine quadDiffNorm_eq_top_of_sheets hq hq0 hr hV hGc hGd hc hrc
    (hDo.inter (chartAt ℂ y₀).open_source) ⟨y₀, hy₀, mem_chart_source ℂ y₀⟩ (y₀ := y₀)
    inter_subset_right fun m => ?_
  obtain ⟨Ω, hΩ, hΩd⟩ := hsheets m
  refine ⟨fun i => Ω i ∩ G ⁻¹' D', fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hGc.mono (hΩ i).2.1).isOpen_inter_preimage (hΩ i).1
      (hDo.inter (chartAt ℂ y₀).open_source)
  · exact inter_subset_left.trans (hΩ i).2.1
  · exact (hΩ i).2.2.1.mono inter_subset_left
  · refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨x, hx, rfl⟩ := hw; exact hx.2
    · have hwD : w ∈ G '' Ω i := by rw [(hΩ i).2.2.2]; exact hw.1
      obtain ⟨x, hx, rfl⟩ := hwD
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
  · intro i j hij
    exact (hΩd hij).mono inter_subset_left inter_subset_left

end Area

end Thurston

end
