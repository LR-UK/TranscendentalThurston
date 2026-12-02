module

public import Thurston.Cylinder.LiftQD
public import Thurston.Cylinder.CylinderData
public import Thurston.Cylinder.SweptArea
public import Thurston.Cylinder.CylinderLift
public import Thurston.Cylinder.DensityAlgebra

@[expose] public section

/-! # Area of the flat density of one cylinder (cylinder density on `Y`, step 1)

For a flat cylinder chart `D` (strip map `F`, height `w`, circumference `ℓ`) of a differential `q`
obeying the transformation law on `F(strip)` (e.g. the lifted differential, ANSWER Q0007), the flat
density `1_{F(strip)} |q|^{1/2}` has area at most `ℓ w`. Scaled by `1/ℓ` it has area at most `w/ℓ`,
the modulus of the cylinder.

* `IsVerticalCylinderChart.natural_of_law`: a vertical chart is a natural parameter in every chart.
* `image_fundRect`: `F` of the fundamental rectangle `[0,ℓ) × (0,w)` is `F(strip)`.
* `volume_fundRect`.
* `FlatCylChart.densityArea_le`, `FlatCylChart.densityArea_smul_le`, `FlatCylChart.isOpen_image`,
  `FlatCylChart.densityArea_smul_le_liftQD`.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **A vertical cylinder chart is a natural parameter in every chart**, for a differential obeying
the transformation law at the points of `F(strip)`. -/
theorem IsVerticalCylinderChart.natural_of_law {q : Y → ℂ → ℂ} {F : ℂ → Y} {w : ℝ}
    (hF : IsVerticalCylinderChart q F w)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ F '' flatStrip w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {u : ℂ} (hu : u ∈ flatStrip w) (y : Y) (hy : F u ∈ (chartAt ℂ y).source) :
    ‖q y (chartComp F y u)‖ * ‖deriv (chartComp F y) u‖ ^ 2 = 1 := by
  obtain ⟨hc, ha, hev⟩ := hF u hu
  set x₀ := F u with hx₀
  have hsrc : x₀ ∈ (chartAt ℂ x₀).source := mem_chart_source ℂ x₀
  set z := chartAt ℂ x₀ x₀ with hz
  have hzt : z ∈ (chartAt ℂ x₀).target := (chartAt ℂ x₀).map_source hsrc
  have hzs : (chartAt ℂ x₀).symm z = x₀ := (chartAt ℂ x₀).left_inv hsrc
  set τ := chartTransition y x₀ with hτ
  obtain ⟨hτd, -⟩ := s23_transition y x₀ hzt (by rw [hzs]; exact hy)
  set k : ℂ → ℂ := fun v' => chartAt ℂ x₀ (F v') with hk
  have hku : k u = z := rfl
  have heq : chartComp F y =ᶠ[𝓝 u] τ ∘ k := by
    filter_upwards [hc.eventually ((chartAt ℂ x₀).open_source.mem_nhds hsrc)] with v hv
    show chartAt ℂ y (F v) = chartAt ℂ y ((chartAt ℂ x₀).symm (chartAt ℂ x₀ (F v)))
    rw [(chartAt ℂ x₀).left_inv hv]
  have hderiv : deriv (chartComp F y) u = deriv τ z * deriv k u := by
    rw [heq.deriv_eq, ← hku]
    exact deriv_comp u (by rw [hku]; exact hτd) ha.differentiableAt
  have hval : chartComp F y u = τ z := by
    show chartAt ℂ y (F u) = chartAt ℂ y ((chartAt ℂ x₀).symm z)
    rw [hzs]
  have h1 : q x₀ z * deriv k u ^ 2 = -1 := hev.self_of_nhds
  rw [hlaw x₀ y z hzt (by rw [hzs]; exact hy) (by rw [hzs]; exact ⟨u, hu, rfl⟩)] at h1
  rw [hval, hderiv, ← norm_pow, ← norm_mul, mul_pow, ← mul_assoc, h1, norm_neg, norm_one]

/-- The fundamental rectangle `[0,ℓ) × (0,w)`. -/
def fundRect (ℓ w : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ico 0 ℓ ∧ z.im ∈ Ioo 0 w}

theorem fundRect_subset (ℓ w : ℝ) : fundRect ℓ w ⊆ flatStrip w := fun _ hz => hz.2

theorem measurableSet_fundRect (ℓ w : ℝ) : MeasurableSet (fundRect ℓ w) :=
  (measurableSet_Ico.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

theorem volume_fundRect {ℓ w : ℝ} (hℓ : 0 < ℓ) : volume (fundRect ℓ w) = ENNReal.ofReal (ℓ * w) := by
  have : fundRect ℓ w = Complex.measurableEquivRealProd ⁻¹' (Ico 0 ℓ ×ˢ Ioo 0 w) := by
    ext z; simp [fundRect, Complex.measurableEquivRealProd]
  rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul hℓ.le]

/-- **The fundamental rectangle covers the cylinder**: `F([0,ℓ) × (0,w)) = F(strip)` for an
`ℓ`-periodic strip map. -/
theorem image_fundRect {F : ℂ → Y} {w ℓ : ℝ} (hℓ : 0 < ℓ)
    (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ) :
    F '' fundRect ℓ w = F '' flatStrip w := by
  refine Subset.antisymm (image_mono (fundRect_subset ℓ w)) ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  set n := toIcoDiv hℓ 0 ζ.re with hn
  set ζ' := ζ - (n : ℂ) * ℓ with hζ'
  have hre : ζ'.re = toIcoMod hℓ 0 ζ.re := by
    rw [toIcoMod, ← hn, zsmul_eq_mul, hζ']; simp
  have him : ζ'.im = ζ.im := by rw [hζ']; simp
  have hζ's : ζ' ∈ flatStrip w := by
    show 0 < ζ'.im ∧ ζ'.im < w; rw [him]; exact hζ
  refine ⟨ζ', ⟨?_, by rw [him]; exact hζ⟩, ?_⟩
  · rw [hre]; simpa using toIcoMod_mem_Ico hℓ 0 ζ.re
  · have := periodic_int_of_strip hper n ζ' hζ's
    rw [hζ', sub_add_cancel] at this
    exact this.symm

namespace FlatCylChart

variable {q : Y → ℂ → ℂ} (D : FlatCylChart q)

/-- The flat area of a cylinder is exactly its circumference times its width. -/
theorem densityArea_eq {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    (hρ : IsDensityFamily (flatDensity q (D.F '' flatStrip D.w))) :
    densityArea (flatDensity q (D.F '' flatStrip D.w)) = ENNReal.ofReal (D.ℓ * D.w) := by
  have hO : IsOpen (flatStrip D.w) := isOpen_flatStrip D.w
  have hG : ∀ u ∈ flatStrip D.w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) D.F u :=
    fun u hu => D.vert.mdifferentiableAt hu
  have hnat := fun u hu y hy => D.vert.natural_of_law hlaw (u := u) hu y hy
  have himg := image_fundRect D.hℓ D.per
  rw [← volume_fundRect D.hℓ, ← himg]
  rw [← himg] at hρ
  have htrace := measurableSet_chartTrace_image hO (fundRect_subset D.ℓ D.w) (measurableSet_fundRect D.ℓ D.w) hG
    (fun u hu y hy h0 => by
      have := hnat u hu y hy
      rw [h0, norm_zero] at this
      norm_num at this)
  rw [densityArea_flatDensity_eq_partition hP htrace hρ]
  refine (flatArea_image_le_and_eq_of_injOn hP hO (fundRect_subset _ _)
    (measurableSet_fundRect _ _) hG hnat).2 ?_
  intro z hz z' hz' he
  obtain ⟨m, hm⟩ := D.inj z hz.2 z' hz'.2 he
  have hre : z'.re = z.re + (m : ℝ) * D.ℓ := by
    rw [hm, Complex.add_re, Complex.mul_re]
    simp
  have hhi : (m : ℝ) < 1 := (mul_lt_mul_iff_left₀ D.hℓ).mp (by linarith [hz.1.1, hz'.1.2])
  have hlo : (-1 : ℝ) < m := (mul_lt_mul_iff_left₀ D.hℓ).mp (by linarith [hz.1.2, hz'.1.1])
  have hhi' : m < 1 := by exact_mod_cast hhi
  have hlo' : -1 < m := by exact_mod_cast hlo
  have hzero : m = 0 := by omega
  simpa [hzero] using hm.symm

/-- **Area of one cylinder**: the flat density of a flat cylinder chart has area at most `ℓ w`. -/
theorem densityArea_le {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    (hρ : IsDensityFamily (flatDensity q (D.F '' flatStrip D.w))) :
    densityArea (flatDensity q (D.F '' flatStrip D.w)) ≤ ENNReal.ofReal (D.ℓ * D.w) :=
  (D.densityArea_eq hP hlaw hρ).le


/-- **The cylinder density `(1/ℓ) · 1_{F(strip)} |q|^{1/2}` has area at most `w/ℓ`**, the modulus
of the cylinder. -/
theorem densityArea_smul_le {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    (hρ : IsDensityFamily (flatDensity q (D.F '' flatStrip D.w))) :
    densityArea (fun y z => ENNReal.ofReal (1 / D.ℓ) * flatDensity q (D.F '' flatStrip D.w) y z) ≤
      ENNReal.ofReal (D.w / D.ℓ) := by
  rw [densityArea_const_mul_le hρ _ ⟨x, P, hP⟩]
  calc ENNReal.ofReal (1 / D.ℓ) ^ 2 * densityArea (flatDensity q (D.F '' flatStrip D.w))
      ≤ ENNReal.ofReal (1 / D.ℓ) ^ 2 * ENNReal.ofReal (D.ℓ * D.w) := by
        gcongr; exact D.densityArea_le hP hlaw hρ
    _ = ENNReal.ofReal (D.w / D.ℓ) := by
        have hℓ := D.hℓ
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The cylinder `F(strip)` is open (invariance of domain on the embedded annulus). -/
theorem isOpen_image : IsOpen (D.F '' flatStrip D.w) := by
  set E := D.annulus with hE
  have heimg : D.F '' flatStrip D.w = E.e '' LiZhongQC.annulus E.r₁ E.r₂ := by
    rw [← D.image_annulus]; rfl
  have hec : ContinuousOn E.e (LiZhongQC.annulus E.r₁ E.r₂) := fun z hz =>
    (E.holo z hz).continuousAt.continuousWithinAt
  rw [heimg]
  exact (LiZhongQC.isOpen_annulus _ _).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hec
    E.inj rfl

/-- On a finite-area flat surface, the width of a cylinder of fixed circumference is bounded. -/
theorem width_le_of_finite_flat_area (hq : IsHolQuadDiff q)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    D.w ≤ (densityArea (flatDensity q univ)).toReal / D.ℓ := by
  let W := D.F '' flatStrip D.w
  have htrace {U : Set Y} (hU : IsOpen U) (y : Y) :
      MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ U} :=
    ((chartAt ℂ y).isOpen_inter_preimage_symm hU).measurableSet
  have hW := htrace D.isOpen_image
  have hU := htrace (U := univ) isOpen_univ
  have hρW := isDensityFamily_flatDensity hq hW
  have hρU := isDensityFamily_flatDensity hq hU
  have harea : ENNReal.ofReal (D.ℓ * D.w) ≤ densityArea (flatDensity q univ) := by
    rw [← D.densityArea_eq hP (fun x y z hz hzy _ => s26u_law hq x y hz hzy) hρW,
      densityArea_flatDensity_eq_partition hP hW hρW, densityArea_flatDensity_eq_partition hP hU hρU]
    exact tsum_le_tsum fun i =>
      lintegral_mono_set (image_mono (inter_subset_inter_right _ (subset_univ W)))
  have hreal := ENNReal.toReal_mono hfin harea
  rw [ENNReal.toReal_ofReal (mul_nonneg D.hℓ.le D.hw.le), mul_comm] at hreal
  exact (le_div_iff₀ D.hℓ).2 hreal

/-- **Cylinder density of the lifted differential** (ANSWER Q0007): for `G` holomorphic on the
cylinder, `(1/ℓ) · 1_{F(strip)} |G^* q|^{1/2}` has area at most `w/ℓ`. -/
theorem densityArea_smul_le_liftQD {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {q₀ : X → ℂ → ℂ} (hq₀ : IsHolQuadDiff q₀) {G : Y → X}
    (D : FlatCylChart (liftQD q₀ G))
    (hG : ∀ p ∈ D.F '' flatStrip D.w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    densityArea (fun y z => ENNReal.ofReal (1 / D.ℓ) *
      flatDensity (liftQD q₀ G) (D.F '' flatStrip D.w) y z) ≤ ENNReal.ofReal (D.w / D.ℓ) :=
  D.densityArea_smul_le hP (fun _ _ _ hz hzy hzW => liftQD_law hz hzy (hG _ hzW))
    (isDensityFamily_flatDensity_liftQD hq₀ D.isOpen_image hG)
end FlatCylChart

end Thurston
