module

public import Thurston.Cylinder.CylinderDensityY
public import Thurston.Analysis.ACChord

@[expose] public section

/-! # The annulus coefficient of the cylinder density (L6(g), exact constants)

If a map `F : ℂ → Y` factors near `z` through a flat cylinder chart, `F = D.F ∘ ζ` with `ζ z` in the
strip, then the annulus coefficient of the flat density of `D` at `z` is exactly `‖Dζ(z)‖`
(natural parameter: `|q|^{1/2} |(φ ∘ D.F)'| = 1`). Hence the annulus coefficient of the cylinder
density is at least `‖Dζ(z)‖ / ℓ_D`.

* `annulusCoeff_flatDensity_of_factor`, `annulusCoeff_cylDensity_ge`, `flat_speed_le_annulusCoeff`,
  `const_mul_eVariationOn_le_ae`, `FlatCylChart.exists_local_factor` (holomorphic local inverse),
  `FlatCylChart.eventuallyEq_comp_of_lift`, `flat_variation_le_lintegral_annulusCoeff`.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **The flat annulus coefficient through a cylinder chart is `‖Dζ‖`.** -/
theorem annulusCoeff_flatDensity_of_factor {q : Y → ℂ → ℂ} (D : FlatCylChart q)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {ζ : ℂ → ℂ} {z : ℂ} (hζs : ζ z ∈ flatStrip D.w) (hF : F =ᶠ[𝓝 z] D.F ∘ ζ)
    (hζ : DifferentiableAt ℝ ζ z) :
    annulusCoeff (flatDensity q (D.F '' flatStrip D.w)) F z = ‖fderiv ℝ ζ z‖ₑ := by
  set y := F z with hy
  have hFz : F z = D.F (ζ z) := hF.self_of_nhds
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hDy : D.F (ζ z) ∈ (chartAt ℂ y).source := by rw [← hFz]; exact hyy
  obtain ⟨hc, -, -⟩ := D.vert (ζ z) hζs
  -- `k = φ_y ∘ D.F` is holomorphic at `ζ z`
  set k : ℂ → ℂ := chartComp D.F y with hk
  have hkd : DifferentiableAt ℂ k (ζ z) := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ y ∘ D.F) (ζ z) :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hDy).comp (ζ z)
        (D.vert.mdifferentiableAt hζs)
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hnat := D.vert.natural_of_law hlaw hζs y hDy
  have hkz : k (ζ z) = chartAt ℂ y y := by
    show chartAt ℂ y (D.F (ζ z)) = _; rw [← hFz]
  have hev : (fun z' => chartAt ℂ y (F z')) =ᶠ[𝓝 z] k ∘ ζ := by
    filter_upwards [hF] with z' hz'
    show chartAt ℂ y (F z') = chartAt ℂ y (D.F (ζ z'))
    rw [hz']; rfl
  have hcomp : HasFDerivAt (k ∘ ζ)
      ((ContinuousLinearMap.mul ℝ ℂ (deriv k (ζ z))).comp (fderiv ℝ ζ z)) z := by
    have h1 : HasFDerivAt k (ContinuousLinearMap.mul ℝ ℂ (deriv k (ζ z))) (ζ z) :=
      (hkd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
    exact h1.comp z hζ.hasFDerivAt
  have hW : chartAt ℂ y y ∈ {w | w ∈ (chartAt ℂ y).target ∧
      (chartAt ℂ y).symm w ∈ D.F '' flatStrip D.w} := by
    refine ⟨(chartAt ℂ y).map_source hyy, ?_⟩
    rw [(chartAt ℂ y).left_inv hyy, hy, hFz]; exact ⟨ζ z, hζs, rfl⟩
  unfold annulusCoeff
  rw [← hy, (hcomp.congr_of_eventuallyEq hev).fderiv]
  simp only [flatDensity, indicator_of_mem hW]
  rw [← ofReal_norm, ← ofReal_norm, norm_mul_comp, ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hval : chartComp D.F y (ζ z) = chartAt ℂ y y := hkz
  rw [hval] at hnat
  have h1 : Real.sqrt ‖q y (chartAt ℂ y y)‖ * ‖deriv k (ζ z)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (deriv k (ζ z))), ← Real.sqrt_mul (norm_nonneg _), hnat,
      Real.sqrt_one]
  rw [← ENNReal.ofReal_mul (by positivity), h1, one_mul]

/-- **The annulus coefficient of the cylinder density** on the `j`-th cylinder is at least
`‖Dζ‖ / ℓ_j`. -/
theorem annulusCoeff_cylDensity_ge {q : Y → ℂ → ℂ} {ι : Type*} (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {ζ : ℂ → ℂ} {z : ℂ} (hζs : ζ z ∈ flatStrip (D j).w) (hF : F =ᶠ[𝓝 z] (D j).F ∘ ζ)
    (hζ : DifferentiableAt ℝ ζ z) :
    ENNReal.ofReal (1 / (D j).ℓ) * ‖fderiv ℝ ζ z‖ₑ ≤ annulusCoeff (cylDensity D) F z := by
  rw [← annulusCoeff_flatDensity_of_factor (D j) hlaw hζs hF hζ]
  unfold annulusCoeff
  rw [← mul_assoc]
  gcongr
  exact le_cylDensity D j _ _


/-- **A.e. version of `const_mul_eVariationOn_le`.** -/
theorem const_mul_eVariationOn_le_ae {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) {K : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ r : ℝ, r ∈ Ioc a b → K * ‖deriv f r‖ₑ ≤ g r) :
    K * eVariationOn f (Icc a b) ≤ ∫⁻ r in Ioc a b, g r :=
  calc K * eVariationOn f (Icc a b) ≤ K * ∫⁻ r in Ioc a b, ‖deriv f r‖ₑ := by
        gcongr; exact eVariationOn_le_lintegral_deriv hab hf
    _ ≤ ∫⁻ r in Ioc a b, K * ‖deriv f r‖ₑ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ r in Ioc a b, g r := setLIntegral_mono_ae' measurableSet_Ioc hg

/-- **Flat speed of a curve through a cylinder** (L6(g)): if `f = ζ ∘ c` near `r` with
`F = D_j.F ∘ ζ` near `c r`, then `|f'(r)| / ℓ_j ≤ ρ_A(c r) |c'(r)|`. -/
theorem flat_speed_le_annulusCoeff {q : Y → ℂ → ℂ} {ι : Type*} (D : ι → FlatCylChart q)
    (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {ζ : ℂ → ℂ} {c f : ℝ → ℂ} {r : ℝ} (hζs : ζ (c r) ∈ flatStrip (D j).w)
    (hF : F =ᶠ[𝓝 (c r)] (D j).F ∘ ζ) (hζ : DifferentiableAt ℝ ζ (c r))
    (hc : DifferentiableAt ℝ c r) (hf : f =ᶠ[𝓝 r] ζ ∘ c) :
    ENNReal.ofReal (1 / (D j).ℓ) * ‖deriv f r‖ₑ ≤
      annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  have hd : HasDerivAt (ζ ∘ c) (fderiv ℝ ζ (c r) (deriv c r)) r :=
    hζ.hasFDerivAt.comp_hasDerivAt r hc.hasDerivAt
  rw [hf.deriv_eq, hd.deriv]
  calc ENNReal.ofReal (1 / (D j).ℓ) * ‖fderiv ℝ ζ (c r) (deriv c r)‖ₑ
      ≤ ENNReal.ofReal (1 / (D j).ℓ) * (‖fderiv ℝ ζ (c r)‖ₑ * ‖deriv c r‖ₑ) := by
        gcongr; exact (fderiv ℝ ζ (c r)).le_opENorm _
    _ = ENNReal.ofReal (1 / (D j).ℓ) * ‖fderiv ℝ ζ (c r)‖ₑ * ‖deriv c r‖ₑ := (mul_assoc _ _ _).symm
    _ ≤ annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
        gcongr; exact annulusCoeff_cylDensity_ge D j hlaw hζs hF hζ

/-- **Local factorisation through a cylinder chart.** If `F` is continuous at `z` and
`F z = D.F ζ₀` with `ζ₀` in the strip, then `F = D.F ∘ ζ` near `z` with `ζ z = ζ₀`, where
`ζ = (φ ∘ D.F)⁻¹ ∘ φ ∘ F` (holomorphic local inverse); `ζ` is real-differentiable at `z` whenever
the chart expression of `F` is. -/
theorem FlatCylChart.exists_local_factor {q : Y → ℂ → ℂ} (D : FlatCylChart q)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {z ζ₀ : ℂ} (hFc : ContinuousAt F z) (hζ₀ : ζ₀ ∈ flatStrip D.w)
    (hFz : F z = D.F ζ₀) :
    ∃ ζ : ℂ → ℂ, ζ z = ζ₀ ∧ ContinuousAt ζ z ∧ F =ᶠ[𝓝 z] D.F ∘ ζ ∧
      (DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z → DifferentiableAt ℝ ζ z) := by
  set y := F z with hy
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hDy : D.F ζ₀ ∈ (chartAt ℂ y).source := by rw [← hFz]; exact hyy
  set k : ℂ → ℂ := chartComp D.F y with hk
  have hO : IsOpen (flatStrip D.w ∩ D.F ⁻¹' (chartAt ℂ y).source) := by
    have hc : ContinuousOn D.F (flatStrip D.w) := fun v hv =>
      (D.vert v hv).1.continuousWithinAt
    exact hc.isOpen_inter_preimage (isOpen_flatStrip D.w) (chartAt ℂ y).open_source
  have hkd : ∀ᶠ v in 𝓝 ζ₀, DifferentiableAt ℂ k v := by
    filter_upwards [hO.mem_nhds ⟨hζ₀, hDy⟩] with v hv
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hv.2).comp v
        (D.vert.mdifferentiableAt hv.1))
  have hka : AnalyticAt ℂ k ζ₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 hkd
  have hnat := D.vert.natural_of_law hlaw hζ₀ y hDy
  have hne : deriv k ζ₀ ≠ 0 := by
    intro h0
    rw [show deriv (chartComp D.F y) ζ₀ = deriv k ζ₀ from rfl, h0, norm_zero] at hnat
    norm_num at hnat
  have hs : HasStrictDerivAt k (deriv k ζ₀) ζ₀ := hka.hasStrictDerivAt
  set L := HasStrictDerivAt.localInverse k (deriv k ζ₀) ζ₀ hs hne with hL
  have hleft := hs.eventually_left_inverse hne
  have hright := hs.eventually_right_inverse hne
  have hLd := hs.to_localInverse hne
  have hkz : k ζ₀ = chartAt ℂ y y := by show chartAt ℂ y (D.F ζ₀) = _; rw [← hFz]
  set g : ℂ → ℂ := fun z' => chartAt ℂ y (F z') with hg
  have hgc : ContinuousAt g z := ((chartAt ℂ y).continuousAt hyy).comp hFc
  have hgz : g z = k ζ₀ := hkz.symm
  have hgt : Tendsto g (𝓝 z) (𝓝 (k ζ₀)) := by rw [← hgz]; exact hgc.tendsto
  have hLz : L (k ζ₀) = ζ₀ := hleft.self_of_nhds
  have hLc : Tendsto (L ∘ g) (𝓝 z) (𝓝 ζ₀) := by
    have := (HasStrictDerivAt.hasDerivAt hLd).continuousAt.tendsto.comp hgt
    convert this using 2; exact hLz.symm
  have hζz : (L ∘ g) z = ζ₀ := by show L (g z) = ζ₀; rw [hgz, hLz]
  refine ⟨L ∘ g, hζz, by rw [ContinuousAt, hζz]; exact hLc, ?_, fun hd => ?_⟩
  · have hDc : ContinuousAt D.F ζ₀ := (D.vert ζ₀ hζ₀).1
    filter_upwards [hgt.eventually hright, hFc.eventually ((chartAt ℂ y).open_source.mem_nhds hyy),
      hLc.eventually (hDc.eventually ((chartAt ℂ y).open_source.mem_nhds hDy))] with z' h1 h2 h3
    refine (chartAt ℂ y).injOn h2 h3 ?_
    exact h1.symm
  · refine DifferentiableAt.comp z ?_ hd
    rw [hgz]
    exact ((HasStrictDerivAt.hasDerivAt hLd).differentiableAt).restrictScalars ℝ

/-- **The strip lift agrees with the local factor** (L6(g)): if `f` is a strip lift of `F ∘ c` near
`r`, continuous at `r`, and `ζ` is a local factor of `F` at `c r` with `ζ (c r) = f r`, then
`f = ζ ∘ c` near `r` (the two differ by periods `nℓ`, and `n = 0` by continuity). -/
theorem FlatCylChart.eventuallyEq_comp_of_lift {q : Y → ℂ → ℂ} (D : FlatCylChart q)
    {F : ℂ → Y} {ζ : ℂ → ℂ} {c f : ℝ → ℂ} {r : ℝ} (hc : ContinuousAt c r)
    (hfc : ContinuousAt f r) (hζc : ContinuousAt ζ (c r)) (hζr : ζ (c r) = f r)
    (hFζ : F =ᶠ[𝓝 (c r)] D.F ∘ ζ)
    (hf : ∀ᶠ r' in 𝓝 r, f r' ∈ flatStrip D.w ∧ D.F (f r') = F (c r')) :
    f =ᶠ[𝓝 r] ζ ∘ c := by
  have hfr : f r ∈ flatStrip D.w := hf.self_of_nhds.1
  have hζt : Tendsto (ζ ∘ c) (𝓝 r) (𝓝 (f r)) := by
    rw [← hζr]; exact hζc.tendsto.comp hc.tendsto
  have hℓ2 : 0 < D.ℓ / 2 := half_pos D.hℓ
  filter_upwards [hf, hc.tendsto.eventually hFζ,
    hζt.eventually ((isOpen_flatStrip D.w).mem_nhds hfr),
    hζt.eventually (Metric.ball_mem_nhds _ hℓ2), hfc.eventually (Metric.ball_mem_nhds _ hℓ2)]
    with r' h1 h2 h3 h4 h5
  obtain ⟨n, hn⟩ := D.inj (f r') h1.1 (ζ (c r')) h3 (by rw [h1.2]; exact h2)
  have hlt : ‖(n : ℂ) * D.ℓ‖ < D.ℓ := by
    have e : (n : ℂ) * D.ℓ = ζ (c r') - f r' := by rw [hn]; ring
    rw [e]
    have h4' : ‖ζ (c r') - f r‖ < D.ℓ / 2 := by simpa [dist_eq_norm] using h4
    have h5' : ‖f r - f r'‖ < D.ℓ / 2 := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using h5
    have := norm_sub_le_norm_sub_add_norm_sub (ζ (c r')) (f r) (f r')
    linarith
  have hn0 : n = 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg D.hℓ.le, Complex.norm_intCast] at hlt
    have h' : |(n : ℝ)| < 1 := by
      by_contra h; push_neg at h; nlinarith [D.hℓ]
    have : |n| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.1 this
  show f r' = ζ (c r')
  rw [hn, hn0]; simp

/-- **Flat variation through a cylinder is paid for by the cylinder density** (L6(g), exact
constants): for a curve `c` with strip lift `f` in the `j`-th cylinder (`D_j.F ∘ f = F ∘ c` on
`[a, b]`, `f` absolutely continuous), `(1/ℓ_j) · Var(f) ≤ ∫ ρ_A(c) |c'|`. -/
theorem flat_variation_le_lintegral_annulusCoeff {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {c f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b) (hfc : ContinuousOn f (Icc a b))
    (hc : Continuous c) (hFc : ∀ r ∈ Icc a b, ContinuousAt F (c r))
    (hfs : ∀ r ∈ Icc a b, f r ∈ flatStrip (D j).w ∧ (D j).F (f r) = F (c r))
    (hd : ∀ᵐ r : ℝ, r ∈ Ioc a b → DifferentiableAt ℝ c r ∧
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c r)) (F z')) (c r)) :
    ENNReal.ofReal (1 / (D j).ℓ) * eVariationOn f (Icc a b) ≤
      ∫⁻ r in Ioc a b, annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  refine const_mul_eVariationOn_le_ae hab hAC ?_
  have hb : ∀ᵐ r : ℝ, r ≠ b := compl_mem_ae_iff.2 (measure_singleton b)
  filter_upwards [hd, hb] with r hdr hrb hr
  have hr' : r ∈ Ioo a b := ⟨hr.1, lt_of_le_of_ne hr.2 hrb⟩
  have hrI : r ∈ Icc a b := Ioo_subset_Icc_self hr'
  have hnhds : Icc a b ∈ 𝓝 r := Icc_mem_nhds hr'.1 hr'.2
  obtain ⟨hdc, hdF⟩ := hdr hr
  obtain ⟨ζ, hζr, hζc, hFζ, hζd⟩ :=
    (D j).exists_local_factor hlaw (hFc r hrI) (hfs r hrI).1 (hfs r hrI).2.symm
  have hfeq : f =ᶠ[𝓝 r] ζ ∘ c :=
    (D j).eventuallyEq_comp_of_lift hc.continuousAt (hfc.continuousAt hnhds) hζc hζr hFζ
      (Filter.mem_of_superset hnhds fun r' hr' => hfs r' hr')
  exact flat_speed_le_annulusCoeff D j hlaw (by rw [hζr]; exact (hfs r hrI).1) hFζ (hζd hdF) hdc
    hfeq
end Thurston
