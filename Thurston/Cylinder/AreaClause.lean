module

public import Thurston.Cylinder.CoeffArea
public import Thurston.Cylinder.CylinderDensityY

@[expose] public section

/-! # The area clause of the density hypothesis (assembly)

* `densityArea_mono`: monotonicity of the area.
* `exists_eps_area`: the weighted-square choice `ε = a/√b`, auxiliary area `a²`, giving
  `(1+ε) b + (1+ε⁻¹) a² = (√b + a)²`.
* `densityArea_sup_le`: `area(ρ_cyl ⊔ ρ_aux) ≤ (√b + a)²` when `area ρ_cyl ≤ b`, `area ρ_aux ≤ η(a, b)`.
* `lintegral_annulusCoeff_sq_le_area`: the annulus area of `ρ_A` is at most `(e^{2t} + 1) · area ρ`
  (from `lintegral_annulusCoeff_sq_le_VE`).
* `aux_combine`, `densityArea_aux_le`: finite maxima of the auxiliary densities and weights.
* `lintegral_annulusCoeff_sq_le_area_of_split`: the area clause from a V/E split with a countable bad set.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Monotonicity of the area.** -/
theorem densityArea_mono {ρ σ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (hσ : IsDensityFamily σ)
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) (h : ∀ y z, ρ y z ≤ σ y z) :
    densityArea ρ ≤ densityArea σ := by
  obtain ⟨x, P, hP⟩ := hP
  rw [densityArea_eq_tsum hρ hP, densityArea_eq_tsum hσ hP]
  exact tsum_le_tsum fun i => lintegral_mono fun z => by gcongr; exact h _ _

/-- **The weighted-square constants**: `ε = a/√b` and auxiliary area `a²` (or `ε = 1`, `a²/2` if
`b = 0`). -/
theorem exists_eps_area {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) :
    ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ε ≠ ⊤ ∧ ∃ η : ℝ≥0∞, η ≠ 0 ∧
      (1 + ε) * ENNReal.ofReal b + (1 + ε⁻¹) * η ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) := by
  rcases hb.eq_or_lt with rfl | hb0
  · refine ⟨1, one_ne_zero, ENNReal.one_ne_top, ENNReal.ofReal (a ^ 2 / 2), by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity, ?_⟩
    rw [ENNReal.ofReal_zero, mul_zero, zero_add, inv_one, Real.sqrt_zero, zero_add,
      show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
    refine ⟨ENNReal.ofReal (a / Real.sqrt b), by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity, ENNReal.ofReal_ne_top,
      ENNReal.ofReal (a ^ 2), by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity, ?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    field_simp
    nlinarith [hsq]

/-- **Area of the combined density**: `area(ρ_cyl ⊔ ρ_aux) ≤ (√b + a)²`. -/
theorem densityArea_sup_le {ρc ρa : Y → ℂ → ℝ≥0∞} (hc : IsDensityFamily ρc)
    (ha' : IsDensityFamily ρa) (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P)
    {b a : ℝ} {ε η : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ⊤)
    (hbound : (1 + ε) * ENNReal.ofReal b + (1 + ε⁻¹) * η ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2))
    (hcb : densityArea ρc ≤ ENNReal.ofReal b) (haη : densityArea ρa ≤ η) :
    densityArea (fun y z => max (ρc y z) (ρa y z)) ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) := by
  have hmax : IsDensityFamily (fun y z => max (ρc y z) (ρa y z)) := by
    refine ⟨fun y => (hc.1 y).max (ha'.1 y), fun y y' => ?_⟩
    filter_upwards [hc.2 y y', ha'.2 y y'] with z h1 h2 hz hzy
    rw [h1 hz hzy, h2 hz hzy]
    exact (max_mul_of_nonneg _ _ (by simp)).symm
  refine le_trans (densityArea_mono hmax (hc.add ha') hP fun y z => max_le_add_of_nonneg
    (by simp) (by simp)) ?_
  refine (densityArea_add_le hc ha' hε0 hεt).trans (le_trans ?_ hbound)
  gcongr

/-- Both regional areas are bounded by the total reference area. -/
theorem regional_densityArea_le_total {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) (V : Set Y) (K : ℝ≥0∞) :
    K * (∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ V), ρ (x i) w ^ 2) +
      ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ Vᶜ), ρ (x i) w ^ 2 ≤
      (K + 1) * densityArea ρ := by
  rw [densityArea_eq_tsum hρ hP, add_mul, one_mul]
  have hpiece : ∀ (W : Set Y), ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2 ≤
      ∑' i, ∫⁻ w in chartAt ℂ (x i) '' P i, ρ (x i) w ^ 2 := fun W =>
    tsum_le_tsum fun i => lintegral_mono_set (image_mono inter_subset_left)
  exact add_le_add (mul_le_mul_right (hpiece V) _) (hpiece Vᶜ)

/-- **Area clause**: the annulus area of the annulus coefficient is at most `(e^{2t} + 1) · area ρ`. -/
theorem lintegral_annulusCoeff_sq_le_area {ρ : Y → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ)
    (hρ : IsDensityFamily ρ) {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {F : ℂ → Y} {A : Set ℂ} (hA : IsOpen A) (hF : ContinuousOn F A) (hinj : InjOn F A)
    {V : Set Y} (hVm : MeasurableSet (A ∩ F ⁻¹' V)) {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' V → ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (F z) (F z')) =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
        DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z)
    (hE : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' Vᶜ →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        dzbar (fun z' => chartAt ℂ (F z) (F z')) z = 0) :
    ∫⁻ z in A, annulusCoeff ρ F z ^ 2 ≤
      (ENNReal.ofReal (Real.exp (2 * t)) + 1) * densityArea ρ := by
  refine (lintegral_annulusCoeff_sq_le_VE hρe hP hA hF hinj hVm ht hV hE).trans ?_
  exact regional_densityArea_le_total hρ hP _ _


/-- **Combining the auxiliary densities**: a finite maximum of exact density families, with weights
dominated by them (`w_i σ ≤ ρ_i`), is an exact density family dominating the maximum weight, which is
lower semicontinuous if all `w_i` are. -/
theorem aux_combine {n : ℕ} {σ : Y → ℂ → ℝ≥0∞} {ρ : Fin n → Y → ℂ → ℝ≥0∞} {w : Fin n → Y → ℝ≥0∞}
    (hρ : ∀ i, IsDensityFamily (ρ i)) (hρe : ∀ i, IsExactDensityFamily (ρ i))
    (hw : ∀ i, LowerSemicontinuous (w i))
    (hdom : ∀ i (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w i ((chartAt ℂ y).symm z) * σ y z ≤ ρ i y z) :
    IsDensityFamily (fun y z => ⨆ i, ρ i y z) ∧ IsExactDensityFamily (fun y z => ⨆ i, ρ i y z) ∧
      LowerSemicontinuous (fun p => ⨆ i, w i p) ∧
      ∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        (⨆ i, w i ((chartAt ℂ y).symm z)) * σ y z ≤ ⨆ i, ρ i y z := by
  refine ⟨isDensityFamily_iSup_fin hρ, isExactDensityFamily_iSup hρe,
    lowerSemicontinuous_iSup hw, fun y z hz => ?_⟩
  rw [ENNReal.iSup_mul]
  exact iSup_mono fun i => hdom i y z hz

/-- **Area of the combined auxiliary density**: at most the sum of the areas. -/
theorem densityArea_aux_le {n : ℕ} {ρ : Fin n → Y → ℂ → ℝ≥0∞} (hρ : ∀ i, IsDensityFamily (ρ i))
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) {η : Fin n → ℝ≥0∞}
    (hη : ∀ i, densityArea (ρ i) ≤ η i) :
    densityArea (fun y z => ⨆ i, ρ i y z) ≤ ∑ i, η i :=
  (densityArea_iSup_fin_le hρ hP).trans (Finset.sum_le_sum fun i _ => hη i)

/-- **Area clause from a V/E split with a countable bad set** (ray assembly glue): `V ⊆ Y` open, the
local stretch form at every point of `A ∩ F⁻¹(V ∖ B)`, `A ∩ F⁻¹ B` countable (e.g. `F` injective and
`B` countable), and a.e. conformality on `A ∩ F⁻¹ Vᶜ`. -/
theorem lintegral_annulusCoeff_sq_le_regions_of_split {ρ : Y → ℂ → ℝ≥0∞}
    (hρe : IsExactDensityFamily ρ) {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ} (hA : IsOpen A) (hF : ContinuousOn F A)
    (hinj : InjOn F A) {V B : Set Y} (hVo : IsOpen V) (hB : (A ∩ F ⁻¹' B).Countable)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ z ∈ A ∩ F ⁻¹' V, F z ∉ B → ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (F z) (F z')) =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
        DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z)
    (hE : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' Vᶜ →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        dzbar (fun z' => chartAt ℂ (F z) (F z')) z = 0) :
    ∫⁻ z in A, annulusCoeff ρ F z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t)) *
          (∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ V), ρ (x i) w ^ 2) +
        ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ Vᶜ), ρ (x i) w ^ 2 := by
  refine lintegral_annulusCoeff_sq_le_VE hρe hP hA hF hinj
    (hF.isOpen_inter_preimage hA hVo).measurableSet ht ?_ hE
  have hnull : ∀ᵐ z ∂volume, z ∉ A ∩ F ⁻¹' B := by
    rw [ae_iff]; simp only [not_not]; exact hB.measure_zero volume
  filter_upwards [hnull] with z hz hzV
  exact hV z hzV fun hb => hz ⟨hzV.1, hb⟩

/-- The regional estimate with both reference areas bounded by the total area. -/
theorem lintegral_annulusCoeff_sq_le_area_of_split {ρ : Y → ℂ → ℝ≥0∞}
    (hρe : IsExactDensityFamily ρ) (hρ : IsDensityFamily ρ) {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {F : ℂ → Y} {A : Set ℂ} (hA : IsOpen A) (hF : ContinuousOn F A)
    (hinj : InjOn F A) {V B : Set Y} (hVo : IsOpen V) (hB : (A ∩ F ⁻¹' B).Countable)
    {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ z ∈ A ∩ F ⁻¹' V, F z ∉ B → ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (F z) (F z')) =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
        DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z)
    (hE : ∀ᵐ z ∂volume, z ∈ A ∩ F ⁻¹' Vᶜ →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z ∧
        dzbar (fun z' => chartAt ℂ (F z) (F z')) z = 0) :
    ∫⁻ z in A, annulusCoeff ρ F z ^ 2 ≤
      (ENNReal.ofReal (Real.exp (2 * t)) + 1) * densityArea ρ := by
  exact (lintegral_annulusCoeff_sq_le_regions_of_split hρe hP hA hF hinj hVo hB ht hV hE).trans
    (regional_densityArea_le_total hρ hP _ _)
end Thurston
