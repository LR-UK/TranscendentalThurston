module

public import Thurston.Cylinder.LeafLoop

@[expose] public section

/-! # Conformal densities on Riemann surfaces and their area (Q0001 design)

These are the step 3c and step 5 representation of a length element `ρ |dz|` on a Riemann surface `Y`.
The design was approved in Codex's answer to Q0001 (`docs/CLAUDE-QUESTIONS.txt`).

* `IsDensityFamily ρ`: measurable nonnegative coefficients `ρ x : ℂ → [0, ∞]` in the preferred
  charts, with the **a.e. overlap law** `ρ_x(z) = ρ_y(τ z) · |τ'(z)|` for `τ = φ_y ∘ φ_x⁻¹`. This
  is Li–Zhong's `chartTransition` with the absolute value of the complex derivative.
* `densityArea ρ`: the infimum over chart partitions (Li–Zhong `IsChartPartition`) of
  `∑ᵢ ∫_{φ_{xᵢ}(Pᵢ)} ρ_{xᵢ}²`.
* `lintegral_sq_chart_change`: the chart change of variables for `ρ²`, using the a.e. law and the
  Jacobian `|τ'|²`.
* `densityArea_eq_tsum`: **partition independence**, so the area is the partition sum over *any*
  chart partition.

Partitions exist on compact or second countable surfaces (Li–Zhong `s26_exists_chartPartition`,
`s82cmp_exists_chartPartition`).
-/

open Set Filter Topology MeasureTheory LiZhongQC Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A **conformal density** `ρ |dz|` on `Y`: measurable coefficients in the preferred charts with
the a.e. overlap law `ρ_x(z) = ρ_y(τ z) · |τ'(z)|`, `τ = chartTransition y x`. -/
def IsDensityFamily (ρ : Y → ℂ → ℝ≥0∞) : Prop :=
  (∀ x, Measurable (ρ x)) ∧ ∀ x y : Y, ∀ᵐ z ∂volume, z ∈ (chartAt ℂ x).target →
    (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      ρ x z = ρ y (chartTransition y x z) * ‖deriv (chartTransition y x) z‖ₑ

/-- The **area** `∬ ρ²` of a density, by chart partitions. -/
def densityArea (ρ : Y → ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (x : ℕ → Y) (P : ℕ → Set Y) (_ : IsChartPartition Y x P),
    ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2

variable [IsManifold 𝓘(ℂ) ω Y]

/-- **Chart change of variables for `ρ²`.** -/
theorem lintegral_sq_chart_change {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (x y : Y)
    {A : Set Y} (hAx : A ⊆ (chartAt ℂ x).source) (hAy : A ⊆ (chartAt ℂ y).source)
    (hAm : MeasurableSet (chartAt ℂ x '' A)) :
    ∫⁻ w in chartAt ℂ y '' A, ρ y w ^ 2 = ∫⁻ z in chartAt ℂ x '' A, ρ x z ^ 2 := by
  set τ := chartTransition y x with hτ
  set s := chartAt ℂ x '' A with hs
  have hmem : ∀ z ∈ s, z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(chartAt ℂ x).map_source (hAx ha), ?_⟩
    rw [(chartAt ℂ x).left_inv (hAx ha)]
    exact hAy ha
  have hdiff : ∀ z ∈ s, DifferentiableAt ℂ τ z := fun z hz =>
    s23_transition_differentiableAt y x (hmem z hz).1 (hmem z hz).2
  have hinj : InjOn τ s := by
    intro z₁ hz₁ z₂ hz₂ h
    have h' : (chartAt ℂ x).symm z₁ = (chartAt ℂ x).symm z₂ :=
      (chartAt ℂ y).injOn (hmem z₁ hz₁).2 (hmem z₂ hz₂).2 h
    rw [← (chartAt ℂ x).right_inv (hmem z₁ hz₁).1, ← (chartAt ℂ x).right_inv (hmem z₂ hz₂).1, h']
  have himg : τ '' s = chartAt ℂ y '' A := by
    ext w
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      show chartAt ℂ y a = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x a))
      rw [(chartAt ℂ x).left_inv (hAx ha)]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨chartAt ℂ x a, ⟨a, ha, rfl⟩, ?_⟩
      show chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x a)) = chartAt ℂ y a
      rw [(chartAt ℂ x).left_inv (hAx ha)]
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
    (fun z hz => ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun_ae hAm ?_
  filter_upwards [hρ.2 x y] with z hlaw hz
  have hd := hdiff z hz
  have hdet : (fderiv ℝ τ z).det = ‖deriv τ z‖ ^ 2 := by
    have e := det_fderiv_eq_jacobian (hd.restrictScalars ℝ)
    rw [show (fderiv ℝ τ z).det = LinearMap.det (fderiv ℝ τ z : ℂ →ₗ[ℝ] ℂ) from rfl, e,
      jacobian, dz_eq_deriv hd, (cauchyRiemann_iff.1 hd).2, norm_zero]
    ring
  rw [hlaw (hmem z hz).1 (hmem z hz).2, hdet, abs_of_nonneg (by positivity), mul_pow,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  ring

/-- **Partition independence.** Two chart partitions give the same partition sum of `ρ²`. -/
theorem partition_sum_sq_eq {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) {x : ℕ → Y}
    {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {y : ℕ → Y} {Q : ℕ → Set Y}
    (hQ : IsChartPartition Y y Q) :
    ∑' j, ∫⁻ w in chartAt ℂ (y j) '' Q j, ρ (y j) w ^ 2 =
      ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 := by
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  obtain ⟨hQsm, hQd, hQc⟩ := hQ
  have hAm : ∀ i j, MeasurableSet (chartAt ℂ (x i) '' (P i ∩ Q j)) := fun i j =>
    s26v_a_measurableSet_inter (x i) (y j) (hPsm i).1 (hQsm j).1 (hPsm i).2 (hQsm j).2
  have hBm : ∀ i j, MeasurableSet (chartAt ℂ (y j) '' (P i ∩ Q j)) := fun i j => by
    rw [inter_comm]
    exact s26v_a_measurableSet_inter (y j) (x i) (hQsm j).1 (hPsm i).1 (hQsm j).2 (hPsm i).2
  have hsrc : ∀ i, ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 =
      ∑' j, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ Q j), ρ (x i) z ^ 2 := by
    intro i
    have hU : chartAt ℂ (x i) '' P i = ⋃ j, chartAt ℂ (x i) '' (P i ∩ Q j) := by
      rw [← image_iUnion, ← inter_iUnion, hQc, inter_univ]
    rw [hU, lintegral_iUnion (hAm i)]
    intro j j' hjj'
    exact Disjoint.image (Disjoint.mono inter_subset_right inter_subset_right (hQd hjj'))
      (chartAt ℂ (x i)).injOn (inter_subset_left.trans (hPsm i).1)
      (inter_subset_left.trans (hPsm i).1)
  have htgt : ∀ j, ∫⁻ w in chartAt ℂ (y j) '' Q j, ρ (y j) w ^ 2 =
      ∑' i, ∫⁻ w in chartAt ℂ (y j) '' (P i ∩ Q j), ρ (y j) w ^ 2 := by
    intro j
    have hU : chartAt ℂ (y j) '' Q j = ⋃ i, chartAt ℂ (y j) '' (P i ∩ Q j) := by
      rw [← image_iUnion, ← iUnion_inter, hPc, univ_inter]
    rw [hU, lintegral_iUnion (hBm · j)]
    intro i i' hii'
    exact Disjoint.image (Disjoint.mono inter_subset_left inter_subset_left (hPd hii'))
      (chartAt ℂ (y j)).injOn (inter_subset_right.trans (hQsm j).1)
      (inter_subset_right.trans (hQsm j).1)
  simp only [htgt, hsrc]
  rw [tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  exact lintegral_sq_chart_change hρ (x i) (y j) (inter_subset_left.trans (hPsm i).1)
    (inter_subset_right.trans (hQsm j).1) (hAm i j)

/-- **The area is the partition sum over any chart partition.** -/
theorem densityArea_eq_tsum {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) {x : ℕ → Y}
    {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    densityArea ρ = ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 := by
  unfold densityArea
  refine le_antisymm (iInf_le_of_le x (iInf_le_of_le P (iInf_le_of_le hP le_rfl))) ?_
  exact le_iInf fun y => le_iInf fun Q => le_iInf fun hQ =>
    le_of_eq (partition_sum_sq_eq hρ hP hQ).symm

/-! ### Pullback to a planar domain -/

/-- The local expression `φ_x ∘ F` of a map `F : ℂ → Y` in the chart at `x`. -/
def chartComp (F : ℂ → Y) (x : Y) : ℂ → ℂ := fun w => chartAt ℂ x (F w)

/-- The piece of the planar domain `Ω` read in the chart of the `i`-th partition piece. -/
def pullPiece (F : ℂ → Y) (Ω : Set ℂ) (_x : ℕ → Y) (P : ℕ → Set Y) (i : ℕ) : Set ℂ :=
  Ω ∩ F ⁻¹' P i

/-- The domain of the chart expression `φ_{x i} ∘ F` inside `Ω`. -/
def pullDom (F : ℂ → Y) (Ω : Set ℂ) (x : ℕ → Y) (i : ℕ) : Set ℂ :=
  Ω ∩ F ⁻¹' (chartAt ℂ (x i)).source

open Classical in
/-- **The pulled-back planar coefficient.** On the piece `Ω ∩ F⁻¹(Pᵢ)`, read in the fixed chart at
`xᵢ`: `ρ_A(w) = ρ_{xᵢ}(φ_{xᵢ}(F w)) · |(φ_{xᵢ} ∘ F)'(w)|`. A measurable extension of the chart
expression is used off its domain. -/
def pullDensity (ρ : Y → ℂ → ℝ≥0∞) (F : ℂ → Y) (Ω : Set ℂ) (x : ℕ → Y) (P : ℕ → Set Y)
    (w : ℂ) : ℝ≥0∞ :=
  ∑' i, (pullPiece F Ω x P i).indicator (fun w =>
    ρ (x i) ((pullDom F Ω x i).piecewise (chartComp F (x i)) (fun _ => 0) w) *
      ‖deriv (chartComp F (x i)) w‖ₑ) w

/-- **The annulus pullback: measurability and the area bound.** For `F` holomorphic and injective
on the open set `Ω`, the planar coefficient `pullDensity` is measurable, and its square integral
over `Ω` is at most the area of `ρ`. -/
theorem pullDensity_measurable_and_area_le {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {F : ℂ → Y} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F w) (hinj : InjOn F Ω) :
    Measurable (pullDensity ρ F Ω x P) ∧
      ∫⁻ w in Ω, pullDensity ρ F Ω x P w ^ 2 ≤ densityArea ρ := by
  classical
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  have hFc : ContinuousOn F Ω := fun w hw => (hF w hw).continuousAt.continuousWithinAt
  set G : ℕ → ℂ → ℂ := fun i => chartComp F (x i) with hG
  set D : ℕ → Set ℂ := fun i => pullDom F Ω x i with hD
  set S : ℕ → Set ℂ := fun i => pullPiece F Ω x P i with hS
  have hDo : ∀ i, IsOpen (D i) := fun i =>
    hFc.isOpen_inter_preimage hΩ (chartAt ℂ (x i)).open_source
  have hGd : ∀ i, ∀ w ∈ D i, DifferentiableAt ℂ (G i) w := fun i w hw => by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (x i) ∘ F) w :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (x i)) hw.2).comp w (hF w hw.1)
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hGc : ∀ i, ContinuousOn (G i) (D i) := fun i w hw =>
    (hGd i w hw).continuousAt.continuousWithinAt
  -- `S i = {w ∈ D i | G i w ∈ φᵢ(Pᵢ)}`
  have hSeq : ∀ i, S i = {w | w ∈ D i ∧ G i w ∈ chartAt ℂ (x i) '' P i} := fun i => by
    ext w
    constructor
    · rintro ⟨hw, hwP⟩
      exact ⟨⟨hw, (hPsm i).1 hwP⟩, F w, hwP, rfl⟩
    · rintro ⟨⟨hw, hws⟩, p, hp, hpw⟩
      refine ⟨hw, ?_⟩
      have : p = F w := (chartAt ℂ (x i)).injOn ((hPsm i).1 hp) hws hpw
      show F w ∈ P i
      rw [← this]; exact hp
  have hSm : ∀ i, MeasurableSet (S i) := fun i => by
    rw [hSeq i]
    exact s26v_a_measurableSet_inter_preimage (hDo i).measurableSet (hGc i) (hPsm i).2
  have hSD : ∀ i, S i ⊆ D i := fun i w hw => ⟨hw.1, (hPsm i).1 hw.2⟩
  -- the pieces are disjoint and cover `Ω`
  have hSdisj : Pairwise fun i j => Disjoint (S i) (S j) := fun i j hij =>
    Set.disjoint_left.2 fun w hi hj => Set.disjoint_left.1 (hPd hij) hi.2 hj.2
  have hScov : Ω = ⋃ i, S i := by
    ext w
    constructor
    · intro hw
      have : F w ∈ ⋃ i, P i := by rw [hPc]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact mem_iUnion.2 ⟨i, hw, hi⟩
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact hi.1
  -- the summands
  set f : ℕ → ℂ → ℝ≥0∞ := fun i w =>
    ρ (x i) ((D i).piecewise (G i) (fun _ => 0) w) * ‖deriv (G i) w‖ₑ with hf
  have hfm : ∀ i, Measurable (f i) := fun i =>
    ((hρ.1 (x i)).comp ((hGc i).measurable_piecewise continuousOn_const
      (hDo i).measurableSet)).mul (measurable_deriv (G i)).eNorm
  have hpd : pullDensity ρ F Ω x P = fun w => ∑' i, (S i).indicator (f i) w := rfl
  have hval : ∀ j, ∀ w ∈ S j, pullDensity ρ F Ω x P w = ρ (x j) (G j w) * ‖deriv (G j) w‖ₑ := by
    intro j w hw
    rw [hpd]
    simp only
    rw [tsum_eq_single j fun i hij => indicator_of_notMem
      (fun hi => Set.disjoint_left.1 (hSdisj hij) hi hw) _]
    rw [indicator_of_mem hw]
    simp only [hf, Set.piecewise_eq_of_mem _ _ _ (hSD j hw)]
  refine ⟨?_, ?_⟩
  · rw [hpd]
    have e : (fun w => ∑' i, (S i).indicator (f i) w) =
        fun w => ⨆ n, ∑ i ∈ Finset.range n, (S i).indicator (f i) w :=
      funext fun w => ENNReal.tsum_eq_iSup_nat
    rw [e]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun i _ => (hfm i).indicator (hSm i)
  -- the area bound, piece by piece
  have hpiece : ∀ i, ∫⁻ w in S i, pullDensity ρ F Ω x P w ^ 2 ≤
      ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 := by
    intro i
    have hinjG : InjOn (G i) (S i) := by
      intro a ha b hb hab
      have h1 : F a = F b :=
        (chartAt ℂ (x i)).injOn (hSD i ha).2 (hSD i hb).2 hab
      exact hinj ha.1 hb.1 h1
    have hderiv : ∀ w ∈ S i, HasFDerivWithinAt (G i) (fderiv ℝ (G i) w) (S i) w := fun w hw =>
      (((hGd i w (hSD i hw)).restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
    have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm i) hderiv hinjG
      (fun z => ρ (x i) z ^ 2)
    have himg : G i '' S i ⊆ chartAt ℂ (x i) '' P i := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨F w, hw.2, rfl⟩
    calc ∫⁻ w in S i, pullDensity ρ F Ω x P w ^ 2
        = ∫⁻ w in S i, ENNReal.ofReal |(fderiv ℝ (G i) w).det| * ρ (x i) (G i w) ^ 2 := by
          refine setLIntegral_congr_fun (hSm i) fun w hw => ?_
          have hd := hGd i w (hSD i hw)
          have hdet : (fderiv ℝ (G i) w).det = ‖deriv (G i) w‖ ^ 2 := by
            have e := det_fderiv_eq_jacobian (hd.restrictScalars ℝ)
            rw [show (fderiv ℝ (G i) w).det = LinearMap.det (fderiv ℝ (G i) w : ℂ →ₗ[ℝ] ℂ)
              from rfl, e, jacobian, dz_eq_deriv hd, (cauchyRiemann_iff.1 hd).2, norm_zero]
            ring
          rw [hval i w hw, hdet, abs_of_nonneg (by positivity),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          ring
      _ = ∫⁻ z in G i '' S i, ρ (x i) z ^ 2 := hcv.symm
      _ ≤ ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 := lintegral_mono_set himg
  calc ∫⁻ w in Ω, pullDensity ρ F Ω x P w ^ 2
      = ∫⁻ w in ⋃ i, S i, pullDensity ρ F Ω x P w ^ 2 := by rw [← hScov]
    _ = ∑' i, ∫⁻ w in S i, pullDensity ρ F Ω x P w ^ 2 := lintegral_iUnion hSm hSdisj _
    _ ≤ ∑' i, ∫⁻ z in chartAt ℂ (x i) '' P i, ρ (x i) z ^ 2 := tsum_le_tsum hpiece
    _ = densityArea ρ := (densityArea_eq_tsum hρ ⟨hPsm, hPd, hPc⟩).symm

end Thurston
