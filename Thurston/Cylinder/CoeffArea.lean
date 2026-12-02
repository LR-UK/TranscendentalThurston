module

public import Thurston.Cylinder.ExactDensity
public import Thurston.Analysis.AreaChange
public import Thurston.Cylinder.EIdentity

@[expose] public section

/-! # The area of the annulus coefficient (ANSWER Q0004, step L4(d6))

Let `F` be continuous and injective on an open `A ⊆ ℂ` with values in `Y`, `ρ` an exact density
family, and `(x_i, P_i)` a chart partition of `Y`. If on `A ∩ F⁻¹(P_i ∩ W)` the fixed-chart
expressions `g_i = φ_{x_i} ∘ F` satisfy `‖Dg_i‖² ≤ K |det Dg_i|` a.e., then
`∫_{A ∩ F⁻¹ W} ρ_A² ≤ K ∑_i ∫_{φ_{x_i}(P_i ∩ W)} ρ_{x_i}²`, i.e. `K` times the area of `ρ` on `W`.

With `W = V`, `K = e^{2t}` and `W = E`, `K = 1` this is the manuscript's area estimate.

* `lintegral_annulusCoeff_sq_le`.
-/

open Set MeasureTheory LiZhongQC Function
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **The area of the annulus coefficient on a region.** -/
theorem lintegral_annulusCoeff_sq_le {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ}
    (hA : IsOpen A) (hF : ContinuousOn F A) (hinj : InjOn F A) {W : Set Y}
    (hWm : MeasurableSet (A ∩ F ⁻¹' W)) {K : ℝ}
    (hK : ∀ i, ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' (P i ∩ W) →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (x i) (F z')) z →
      ‖fderiv ℝ (fun z' => chartAt ℂ (x i) (F z')) z‖ ^ 2 ≤
        K * |(fderiv ℝ (fun z' => chartAt ℂ (x i) (F z')) z).det|) :
    ∫⁻ z in A ∩ F ⁻¹' W, annulusCoeff ρ F z ^ 2 ≤
      ENNReal.ofReal K * ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2 := by
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  set B : ℕ → Set ℂ := fun i => A ∩ F ⁻¹' (P i ∩ W) with hB
  -- measurability of the pieces
  have hBm : ∀ i, MeasurableSet (B i) := fun i => by
    have hU : IsOpen (A ∩ F ⁻¹' (chartAt ℂ (x i)).source) :=
      hF.isOpen_inter_preimage hA (chartAt ℂ (x i)).open_source
    have hgc : ContinuousOn (fun z => chartAt ℂ (x i) (F z)) (A ∩ F ⁻¹' (chartAt ℂ (x i)).source) :=
      fun z hz => ((chartAt ℂ (x i)).continuousAt hz.2).comp_continuousWithinAt
        ((hF z hz.1).mono inter_subset_left)
    have hAP : A ∩ F ⁻¹' P i = {z | z ∈ A ∩ F ⁻¹' (chartAt ℂ (x i)).source ∧
        chartAt ℂ (x i) (F z) ∈ chartAt ℂ (x i) '' P i} := by
      ext z
      constructor
      · rintro ⟨hzA, hzP⟩
        exact ⟨⟨hzA, (hPsm i).1 hzP⟩, F z, hzP, rfl⟩
      · rintro ⟨⟨hzA, hzs⟩, p, hp, hpz⟩
        have hpz' : p = F z := (chartAt ℂ (x i)).injOn ((hPsm i).1 hp) hzs hpz
        exact ⟨hzA, show F z ∈ P i from hpz' ▸ hp⟩
    have h1 : MeasurableSet (A ∩ F ⁻¹' P i) := by
      rw [hAP]
      exact s26v_a_measurableSet_inter_preimage hU.measurableSet hgc (hPsm i).2
    have : B i = (A ∩ F ⁻¹' P i) ∩ (A ∩ F ⁻¹' W) := by
      ext z; simp only [hB, mem_inter_iff, mem_preimage]; tauto
    rw [this]; exact h1.inter hWm
  have hBd : Pairwise (Disjoint on B) := fun i j hij =>
    Set.disjoint_left.2 fun z hzi hzj => Set.disjoint_left.1 (hPd hij) hzi.2.1 hzj.2.1
  have hBU : A ∩ F ⁻¹' W = ⋃ i, B i := by
    ext z
    constructor
    · rintro ⟨hzA, hzW⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hPc.symm ▸ mem_univ (F z) : F z ∈ ⋃ i, P i)
      exact mem_iUnion.2 ⟨i, hzA, hi, hzW⟩
    · intro hz
      obtain ⟨i, hzA, -, hzW⟩ := mem_iUnion.1 hz
      exact ⟨hzA, hzW⟩
  rw [hBU, lintegral_iUnion hBm hBd, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  -- on the piece `B i`, the coefficient is the fixed-chart one
  set g : ℂ → ℂ := fun z => chartAt ℂ (x i) (F z) with hg
  have hcoef : ∀ z ∈ B i, annulusCoeff ρ F z ^ 2 = ρ (x i) (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2 :=
    fun z hz => by
      rw [← annulusCoeff_chart hρ (hF.continuousAt (hA.mem_nhds hz.1)) ((hPsm i).1 hz.2.1),
        mul_pow]
  rw [setLIntegral_congr_fun (hBm i) hcoef]
  have hginj : InjOn g (B i) := fun a ha b hb hab =>
    hinj ha.1 hb.1 ((chartAt ℂ (x i)).injOn ((hPsm i).1 ha.2.1) ((hPsm i).1 hb.2.1) hab)
  calc ∫⁻ z in B i, ρ (x i) (g z) ^ 2 * ‖fderiv ℝ g z‖ₑ ^ 2
      ≤ ENNReal.ofReal K * ∫⁻ w in g '' B i, ρ (x i) w ^ 2 :=
        lintegral_sq_mul_norm_fderiv_le (hBm i) hginj (ρ (x i)) (hK i)
    _ ≤ ENNReal.ofReal K * ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2 := by
        gcongr
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨F z, hz.2, rfl⟩


/-- **The area on a conformal region `E`** (`K = 1`): if `F` is differentiable with `∂_{z̄} = 0` in
the preferred chart at almost every point of `A ∩ F⁻¹ W`, then
`∫_{A ∩ F⁻¹ W} ρ_A² ≤ ∑_i ∫_{φ_{x_i}(P_i ∩ W)} ρ_{x_i}²`, the area of `ρ` on `W`. -/
theorem lintegral_annulusCoeff_sq_le_conformal {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ}
    (hA : IsOpen A) (hF : ContinuousOn F A) (hinj : InjOn F A) {W : Set Y}
    (hWm : MeasurableSet (A ∩ F ⁻¹' W))
    (hconf : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' W →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        dzbar (fun z' => chartAt ℂ (F z) (F z')) z = 0) :
    ∫⁻ z in A ∩ F ⁻¹' W, annulusCoeff ρ F z ^ 2 ≤
      ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2 := by
  have h := lintegral_annulusCoeff_sq_le hρ hP hA hF hinj hWm (K := 1) fun i => by
    filter_upwards [hconf] with z hz hzB _
    have hzW : z ∈ A ∩ F ⁻¹' W := ⟨hzB.1, hzB.2.2⟩
    obtain ⟨hdy, h0⟩ := hz hzW
    set y := F z with hy
    have hxs : F z ∈ (chartAt ℂ (x i)).source := (hP.1 i).1 hzB.2.1
    have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
    have hyt : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
    have hyx : (chartAt ℂ y).symm (chartAt ℂ y y) ∈ (chartAt ℂ (x i)).source := by
      rw [(chartAt ℂ y).left_inv hyy]; exact hxs
    have hτ : DifferentiableAt ℂ (chartTransition (x i) y) (chartAt ℂ y y) :=
      (s23_transition (x i) y hyt hyx).1
    have hFc : ContinuousAt F z := hF.continuousAt (hA.mem_nhds hzB.1)
    have heq : (fun z' => chartAt ℂ (x i) (F z')) =ᶠ[nhds z]
        chartTransition (x i) y ∘ fun z' => chartAt ℂ y (F z') := by
      filter_upwards [hFc.eventually ((chartAt ℂ y).open_source.mem_nhds hyy)] with z' hz'
      show chartAt ℂ (x i) (F z') = chartAt ℂ (x i) ((chartAt ℂ y).symm (chartAt ℂ y (F z')))
      rw [(chartAt ℂ y).left_inv hz']
    obtain ⟨hdx, h0x⟩ := dzbar_eq_zero_of_eventuallyEq_comp heq hτ hdy h0
    rw [norm_sq_fderiv_of_dzbar_eq_zero hdx h0x, one_mul]
    exact le_abs_self _
  rwa [ENNReal.ofReal_one, one_mul] at h

/-- The bound `‖D‖² ≤ K |det D|` is invariant under post-composition with a complex scalar. -/
theorem norm_sq_le_det_mul_comp {K : ℝ} {T : ℂ →L[ℝ] ℂ} (hT : ‖T‖ ^ 2 ≤ K * |T.det|) (c : ℂ) :
    ‖(ContinuousLinearMap.mul ℝ ℂ c).comp T‖ ^ 2 ≤
      K * |((ContinuousLinearMap.mul ℝ ℂ c).comp T).det| := by
  rw [norm_mul_comp, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, det_mulCLM, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
  have : (T : ℂ →ₗ[ℝ] ℂ).det = T.det := rfl
  rw [this]
  nlinarith [sq_nonneg ‖c‖]

/-- **The area on a region with a preferred-chart bound** `‖DF‖² ≤ K |det DF|` a.e.:
`∫_{A ∩ F⁻¹ W} ρ_A² ≤ K · area(ρ on W)`. -/
theorem lintegral_annulusCoeff_sq_le_pref {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ}
    (hA : IsOpen A) (hF : ContinuousOn F A) (hinj : InjOn F A) {W : Set Y}
    (hWm : MeasurableSet (A ∩ F ⁻¹' W)) {K : ℝ}
    (hpref : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' W →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        ‖fderiv ℝ (fun z' => chartAt ℂ (F z) (F z')) z‖ ^ 2 ≤
          K * |(fderiv ℝ (fun z' => chartAt ℂ (F z) (F z')) z).det|) :
    ∫⁻ z in A ∩ F ⁻¹' W, annulusCoeff ρ F z ^ 2 ≤
      ENNReal.ofReal K * ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2 := by
  refine lintegral_annulusCoeff_sq_le hρ hP hA hF hinj hWm fun i => ?_
  filter_upwards [hpref] with z hz hzB _
  obtain ⟨hdy, hb⟩ := hz ⟨hzB.1, hzB.2.2⟩
  set y := F z with hy
  have hxs : F z ∈ (chartAt ℂ (x i)).source := (hP.1 i).1 hzB.2.1
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hyt : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hyx : (chartAt ℂ y).symm (chartAt ℂ y y) ∈ (chartAt ℂ (x i)).source := by
    rw [(chartAt ℂ y).left_inv hyy]; exact hxs
  have hτ : DifferentiableAt ℂ (chartTransition (x i) y) (chartAt ℂ y y) :=
    (s23_transition (x i) y hyt hyx).1
  have hFc : ContinuousAt F z := hF.continuousAt (hA.mem_nhds hzB.1)
  have heq : (fun z' => chartAt ℂ (x i) (F z')) =ᶠ[nhds z]
      chartTransition (x i) y ∘ fun z' => chartAt ℂ y (F z') := by
    filter_upwards [hFc.eventually ((chartAt ℂ y).open_source.mem_nhds hyy)] with z' hz'
    show chartAt ℂ (x i) (F z') = chartAt ℂ (x i) ((chartAt ℂ y).symm (chartAt ℂ y (F z')))
    rw [(chartAt ℂ y).left_inv hz']
  have h1 : HasFDerivAt (chartTransition (x i) y)
      (ContinuousLinearMap.mul ℝ ℂ (deriv (chartTransition (x i) y) (chartAt ℂ y y)))
      (chartAt ℂ y y) :=
    (hτ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hcomp := (h1.comp z hdy.hasFDerivAt).congr_of_eventuallyEq heq
  rw [hcomp.fderiv]
  exact norm_sq_le_det_mul_comp hb _

/-- **The area of the annulus coefficient** (manuscript area rule): with the local stretch form on
`V` and conformality on `E = Vᶜ`, `∫_A ρ_A² ≤ e^{2t} area(ρ on V) + area(ρ on E)`. -/
theorem lintegral_annulusCoeff_sq_le_VE {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ}
    (hA : IsOpen A) (hF : ContinuousOn F A) (hinj : InjOn F A) {V : Set Y}
    (hVm : MeasurableSet (A ∩ F ⁻¹' V)) {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' V → ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (F z) (F z')) =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
        DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z)
    (hE : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' Vᶜ →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        dzbar (fun z' => chartAt ℂ (F z) (F z')) z = 0) :
    ∫⁻ z in A, annulusCoeff ρ F z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t)) *
          (∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ V), ρ (x i) w ^ 2) +
        ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ Vᶜ), ρ (x i) w ^ 2 := by
  have hEm : MeasurableSet (A ∩ F ⁻¹' Vᶜ) := by
    have : A ∩ F ⁻¹' Vᶜ = A \ (A ∩ F ⁻¹' V) := by ext z; simp
    rw [this]; exact hA.measurableSet.diff hVm
  have hsplit : A = (A ∩ F ⁻¹' V) ∪ (A ∩ F ⁻¹' Vᶜ) := by ext z; simp
  have hdisj : Disjoint (A ∩ F ⁻¹' V) (A ∩ F ⁻¹' Vᶜ) :=
    Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2
  rw [hsplit, lintegral_union hEm hdisj]
  refine add_le_add ?_ ?_
  · refine lintegral_annulusCoeff_sq_le_pref hρ hP hA hF hinj hVm ?_
    filter_upwards [hV] with z hz hzV
    obtain ⟨N, g, heq, hN, hg⟩ := hz hzV
    exact norm_sq_fderiv_le_of_eventuallyEq_stretch ht heq hN hg
  · exact lintegral_annulusCoeff_sq_le_conformal hρ hP hA hF hinj hEm hE

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The chart-partition pieces `A ∩ F⁻¹(P_i)` are measurable. -/
theorem measurableSet_inter_preimage_piece {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ} (hA : IsOpen A) (hF : ContinuousOn F A)
    (i : ℕ) : MeasurableSet (A ∩ F ⁻¹' P i) := by
  have hU : IsOpen (A ∩ F ⁻¹' (chartAt ℂ (x i)).source) :=
    hF.isOpen_inter_preimage hA (chartAt ℂ (x i)).open_source
  have hgc : ContinuousOn (fun z => chartAt ℂ (x i) (F z)) (A ∩ F ⁻¹' (chartAt ℂ (x i)).source) :=
    fun z hz => ((chartAt ℂ (x i)).continuousAt hz.2).comp_continuousWithinAt
      ((hF z hz.1).mono inter_subset_left)
  have hAP : A ∩ F ⁻¹' P i = {z | z ∈ A ∩ F ⁻¹' (chartAt ℂ (x i)).source ∧
      chartAt ℂ (x i) (F z) ∈ chartAt ℂ (x i) '' P i} := by
    ext z
    constructor
    · rintro ⟨hzA, hzP⟩
      exact ⟨⟨hzA, (hP.1 i).1 hzP⟩, F z, hzP, rfl⟩
    · rintro ⟨⟨hzA, hzs⟩, p, hp, hpz⟩
      have hpz' : p = F z := (chartAt ℂ (x i)).injOn ((hP.1 i).1 hp) hzs hpz
      exact ⟨hzA, show F z ∈ P i from hpz' ▸ hp⟩
  rw [hAP]
  exact s26v_a_measurableSet_inter_preimage hU.measurableSet hgc (hP.1 i).2

/-- **Measurability of the annulus coefficient** (for `CylinderDensityHyp`): on each chart-partition
piece it is the fixed-chart expression, which is measurable. -/
theorem measurable_indicator_annulusCoeff {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    (hρm : ∀ y, Measurable (ρ y)) {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {F : ℂ → Y} {A : Set ℂ} (hA : IsOpen A) (hF : ContinuousOn F A) :
    Measurable (A.indicator (annulusCoeff ρ F)) := by
  classical
  set B : ℕ → Set ℂ := fun i => A ∩ F ⁻¹' P i with hB
  have hBm : ∀ i, MeasurableSet (B i) := measurableSet_inter_preimage_piece hP hA hF
  set U : ℕ → Set ℂ := fun i => A ∩ F ⁻¹' (chartAt ℂ (x i)).source with hU
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    hF.isOpen_inter_preimage hA (chartAt ℂ (x i)).open_source
  have hgc : ∀ i, ContinuousOn (fun z => chartAt ℂ (x i) (F z)) (U i) := fun i z hz =>
    ((chartAt ℂ (x i)).continuousAt hz.2).comp_continuousWithinAt
      ((hF z hz.1).mono inter_subset_left)
  set g : ℕ → ℂ → ℂ := fun i => (U i).piecewise (fun z => chartAt ℂ (x i) (F z)) (fun _ => 0)
    with hg
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (hgc i).measurable_piecewise continuousOn_const (hUo i).measurableSet
  set h : ℕ → ℂ → ℝ≥0∞ := fun i z =>
    ρ (x i) (g i z) * ‖fderiv ℝ (fun z' => chartAt ℂ (x i) (F z')) z‖ₑ with hh
  have hhm : ∀ i, Measurable (h i) := fun i =>
    ((hρm (x i)).comp (hgm i)).mul (measurable_fderiv ℝ _).eNorm
  have hBU : ∀ i, B i ⊆ U i := fun i z hz => ⟨hz.1, (hP.1 i).1 hz.2⟩
  have hcoef : ∀ i, ∀ z ∈ B i, annulusCoeff ρ F z = h i z := fun i z hz => by
    rw [← annulusCoeff_chart hρ (hF.continuousAt (hA.mem_nhds hz.1)) ((hP.1 i).1 hz.2)]
    simp only [hh, hg, Set.piecewise_eq_of_mem _ _ _ (hBU i hz)]
  have heq : A.indicator (annulusCoeff ρ F) = fun z => ∑' i, (B i).indicator (h i) z := by
    funext z
    by_cases hzA : z ∈ A
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hP.2.2.symm ▸ mem_univ (F z) : F z ∈ ⋃ i, P i)
      have hzB : z ∈ B i := ⟨hzA, hi⟩
      rw [indicator_of_mem hzA, tsum_eq_single i, indicator_of_mem hzB, hcoef i z hzB]
      intro j hj
      refine indicator_of_notMem (fun hzj => ?_) _
      exact Set.disjoint_left.1 (hP.2.1 hj) hzj.2 hi
    · rw [indicator_of_notMem hzA]
      symm
      refine tsum_eq_zero_iff.2 fun i => indicator_of_notMem (fun (hz : z ∈ B i) => hzA hz.1) _
  rw [heq]
  have htsum : (fun z => ∑' i, (B i).indicator (h i) z) =
      fun z => ⨆ n, ∑ i ∈ Finset.range n, (B i).indicator (h i) z :=
    funext fun z => ENNReal.tsum_eq_iSup_nat
  rw [htsum]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun i _ => (hhm i).indicator (hBm i)
end Thurston
