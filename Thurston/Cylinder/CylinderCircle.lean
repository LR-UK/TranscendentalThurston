module

public import Thurston.Cylinder.CylinderCoeff
public import Thurston.Analysis.VarGlue
public import Thurston.Cylinder.PenaltyCoeff

@[expose] public section

/-! # Flat variation of a curve lying in a cylinder (L6(g))

For a curve `c` whose image under `F` lies in the `j`-th cylinder, with a continuous strip lift `f`
(`D_j.F ∘ f = F ∘ c` on `ℝ`), local absolute continuity of `F ∘ c` in charts (as supplied on almost
every circle by `ae_locAC_circle`) makes the strip lift locally absolutely continuous (holomorphic,
hence locally Lipschitz, local inverse of `φ_x ∘ D_j.F`), and the exact-constant bound
`(1/ℓ_j) · Var(f, [a, b]) ≤ ∫_{(a,b]} ρ_A(c) |c'|` follows by gluing (`VarGlue`).

* `FlatCylChart.exists_locAC_lift`, `flat_variation_le_lintegral_annulusCoeff_of_locAC`,
  `one_le_lintegral_annulusCoeff_of_winding`, `const_mul_abs_im_sub_le_of_locAC`, `transverse_le_lintegral` (L6(e) transverse bound).
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- An eventual property near `θ₀` holds on a closed interval around `θ₀`. -/
theorem exists_Icc_of_eventually {P : ℝ → Prop} {θ₀ : ℝ} (h : ∀ᶠ θ in 𝓝 θ₀, P θ) :
    ∃ c d : ℝ, c < θ₀ ∧ θ₀ < d ∧ ∀ θ ∈ Icc c d, P θ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨θ₀ - ε / 2, θ₀ + ε / 2, by linarith, by linarith, fun θ hθ => hP ?_⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2]

/-- **The strip lift is locally absolutely continuous** where the chart expression of `F ∘ c` is. -/
theorem FlatCylChart.exists_locAC_lift {q : Y → ℂ → ℂ} (D : FlatCylChart q)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ D.F '' flatStrip D.w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {c f : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ θ, f θ ∈ flatStrip D.w ∧ D.F (f θ) = F (c θ)) {θ₀ : ℝ} {x : Y} {c₀ d₀ : ℝ}
    (hc₀ : c₀ < θ₀) (hd₀ : θ₀ < d₀) (hsrc : ∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source)
    (hAC : AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀) :
    ∃ c₁ d₁ : ℝ, c₁ < θ₀ ∧ θ₀ < d₁ ∧ AbsolutelyContinuousOnInterval f c₁ d₁ := by
  set ζ₀ := f θ₀ with hζ₀
  have hζs : ζ₀ ∈ flatStrip D.w := (hfs θ₀).1
  have hDx : D.F ζ₀ ∈ (chartAt ℂ x).source := by
    rw [(hfs θ₀).2]; exact hsrc θ₀ ⟨hc₀.le, hd₀.le⟩
  set k : ℂ → ℂ := chartComp D.F x with hk
  have hO : IsOpen (flatStrip D.w ∩ D.F ⁻¹' (chartAt ℂ x).source) := by
    have hc : ContinuousOn D.F (flatStrip D.w) := fun v hv => (D.vert v hv).1.continuousWithinAt
    exact hc.isOpen_inter_preimage (isOpen_flatStrip D.w) (chartAt ℂ x).open_source
  have hkd : ∀ᶠ v in 𝓝 ζ₀, DifferentiableAt ℂ k v := by
    filter_upwards [hO.mem_nhds ⟨hζs, hDx⟩] with v hv
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hv.2).comp v
        (D.vert.mdifferentiableAt hv.1))
  have hka : AnalyticAt ℂ k ζ₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 hkd
  have hnat := D.vert.natural_of_law hlaw hζs x hDx
  have hne : deriv k ζ₀ ≠ 0 := by
    intro h0
    rw [show deriv (chartComp D.F x) ζ₀ = deriv k ζ₀ from rfl, h0, norm_zero] at hnat
    norm_num at hnat
  have hs : HasStrictDerivAt k (deriv k ζ₀) ζ₀ := hka.hasStrictDerivAt
  set L := HasStrictDerivAt.localInverse k (deriv k ζ₀) ζ₀ hs hne with hL
  have hleft := hs.eventually_left_inverse hne
  have hLd := hs.to_localInverse hne
  obtain ⟨K, s, hsn, hLip⟩ := (HasStrictDerivAt.hasStrictFDerivAt hLd).exists_lipschitzOnWith
  -- the chart expression `h = φ_x ∘ F ∘ c` equals `k ∘ f` on `[c₀, d₀]`
  set h : ℝ → ℂ := fun θ => chartAt ℂ x (F (c θ)) with hh
  have hkf : ∀ θ, k (f θ) = h θ := fun θ => by
    show chartAt ℂ x (D.F (f θ)) = chartAt ℂ x (F (c θ)); rw [(hfs θ).2]
  have hcd0 : c₀ ≤ d₀ := hc₀.le.trans hd₀.le
  have hhc : ContinuousAt h θ₀ := by
    have hco := hAC.continuousOn
    rw [uIcc_of_le hcd0] at hco
    exact hco.continuousAt (Icc_mem_nhds hc₀ hd₀)
  have hh0 : h θ₀ = k ζ₀ := (hkf θ₀).symm
  have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ioo c₀ d₀ ∧ h θ ∈ s ∧ L (k (f θ)) = f θ := by
    have h1 : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ioo c₀ d₀ := Ioo_mem_nhds hc₀ hd₀
    have h2 : ∀ᶠ θ in 𝓝 θ₀, h θ ∈ s := hhc.tendsto.eventually (by rw [hh0]; exact hsn)
    have h3 : ∀ᶠ θ in 𝓝 θ₀, L (k (f θ)) = f θ := hf.continuousAt.tendsto.eventually hleft
    filter_upwards [h1, h2, h3] with θ a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨c₁, d₁, hc₁, hd₁, hP⟩ := exists_Icc_of_eventually hev
  have hcd : c₁ ≤ d₁ := hc₁.le.trans hd₁.le
  refine ⟨c₁, d₁, hc₁, hd₁, ?_⟩
  have hsub : uIcc c₁ d₁ ⊆ uIcc c₀ d₀ := by
    rw [uIcc_of_le hcd, uIcc_of_le (hc₀.le.trans hd₀.le)]
    exact Icc_subset_Icc (hP c₁ ⟨le_rfl, hcd⟩).1.1.le (hP d₁ ⟨hcd, le_rfl⟩).1.2.le
  have hmaps : MapsTo h (uIcc c₁ d₁) s := fun θ hθ => by
    rw [uIcc_of_le hcd] at hθ; exact (hP θ hθ).2.1
  refine (hLip.comp_absolutelyContinuousOnInterval hmaps (hAC.mono hsub)).congr fun θ hθ => ?_
  rw [uIcc_of_le hcd] at hθ
  show L (h θ) = f θ
  rw [← hkf θ]; exact (hP θ hθ).2.2


/-- **Exact-constant flat variation bound for a curve in a cylinder** (L6(g)): if `F ∘ c` is locally
absolutely continuous in charts (e.g. an a.e. circle, `ae_locAC_circle`) and lifts continuously to
the strip of the `j`-th cylinder, then `(1/ℓ_j) · Var(f, [a, b]) ≤ ∫_{(a,b]} ρ_A(c) |c'|`. -/
theorem flat_variation_le_lintegral_annulusCoeff_of_locAC {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {c f : ℝ → ℂ} (hc : Continuous c) (hcd : ∀ θ, DifferentiableAt ℝ c θ)
    (hf : Continuous f) (hfs : ∀ θ, f θ ∈ flatStrip (D j).w ∧ (D j).F (f θ) = F (c θ))
    (hFc : ∀ θ, ContinuousAt F (c θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ))
    {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (1 / (D j).ℓ) * eVariationOn f (Icc a b) ≤
      ∫⁻ r in Ioc a b, annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  refine const_mul_eVariationOn_le_of_local hab fun θ _ => ?_
  obtain ⟨x, c₀, d₀, h1, h2, hsrc, hAC⟩ := hloc θ
  obtain ⟨c₁, d₁, h3, h4, hAC1⟩ := (D j).exists_locAC_lift hlaw hf hfs h1 h2 hsrc hAC
  refine ⟨c₁, d₁, h3, h4, fun a' b' ha' hab' hb' => ?_⟩
  refine flat_variation_le_lintegral_annulusCoeff D j hlaw hab' (hAC1.mono ?_) hf.continuousOn hc
    (fun r _ => hFc r) (fun r _ => hfs r) (hd.mono fun r hr _ => ⟨hcd r, hr⟩)
  rw [uIcc_of_le hab', uIcc_of_le (h3.le.trans h4.le)]
  exact Icc_subset_Icc ha' hb'

/-- **A winding curve in a cylinder has `ρ_A`-length at least one** (L6(g)): if moreover the strip
lift winds, `f b = f a + nℓ_j` with `n ≠ 0`, then `1 ≤ ∫_{(a,b]} ρ_A(c) |c'|`. -/
theorem one_le_lintegral_annulusCoeff_of_winding {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {F : ℂ → Y} {c f : ℝ → ℂ} (hc : Continuous c) (hcd : ∀ θ, DifferentiableAt ℝ c θ)
    (hf : Continuous f) (hfs : ∀ θ, f θ ∈ flatStrip (D j).w ∧ (D j).F (f θ) = F (c θ))
    (hFc : ∀ θ, ContinuousAt F (c θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ))
    {a b : ℝ} (hab : a ≤ b) {m : ℤ} (hm : m ≠ 0) (hw : f b = f a + m * (D j).ℓ) :
    1 ≤ ∫⁻ r in Ioc a b, annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  refine le_trans ?_ (flat_variation_le_lintegral_annulusCoeff_of_locAC D j hlaw hc hcd hf hfs hFc
    hloc hd hab)
  have hℓ := (D j).hℓ
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / (D j).ℓ) * ENNReal.ofReal (D j).ℓ := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hℓ.ne',
          ENNReal.ofReal_one]
    _ ≤ _ := by gcongr; exact le_eVariationOn_of_winding hab hℓ.le hm hw

/-- **Integrated transverse bound from local absolute continuity** (L6(e), `δ_n`): if `f` is locally
absolutely continuous around every point of `[a, b]` and `K |Im f'| ≤ g` a.e. on a larger interval
`(a₀, b₀] ⊃ [a, b]`, then `K |Im f(b) - Im f(a)| ≤ ∫_{(a,b]} g` (gluing of variation bounds for
`Im f`). -/
theorem const_mul_abs_im_sub_le_of_locAC {f : ℝ → ℂ} {a b a₀ b₀ : ℝ} (hab : a ≤ b)
    (ha₀ : a₀ < a) (hb₀ : b < b₀)
    (hloc : ∀ θ ∈ Icc a b, ∃ c d : ℝ, c < θ ∧ θ < d ∧ AbsolutelyContinuousOnInterval f c d)
    {K : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ r : ℝ, r ∈ Ioc a₀ b₀ → K * ENNReal.ofReal |(deriv f r).im| ≤ g r) :
    K * ENNReal.ofReal |(f b).im - (f a).im| ≤ ∫⁻ r in Ioc a b, g r := by
  set h : ℝ → ℂ := fun r => ((f r).im : ℂ) with hh
  have hL : LipschitzWith 1 (fun w : ℂ => ((w.im : ℝ) : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [NNReal.coe_one, one_mul, Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hvar : K * eVariationOn h (Icc a b) ≤ ∫⁻ r in Ioc a b, g r := by
    refine const_mul_eVariationOn_le_of_local hab fun θ hθ => ?_
    obtain ⟨c, d, hc, hd, hAC⟩ := hloc θ hθ
    refine ⟨max c a₀, min d b₀, max_lt hc (ha₀.trans_le hθ.1), lt_min hd (hθ.2.trans_lt hb₀),
      fun a' b' ha' hab' hb' => ?_⟩
    have hsub : uIcc a' b' ⊆ uIcc c d := by
      rw [uIcc_of_le hab', uIcc_of_le (hc.le.trans hd.le)]
      exact Icc_subset_Icc ((le_max_left _ _).trans ha') (hb'.trans (min_le_left _ _))
    have hfAC := hAC.mono hsub
    have hhAC : AbsolutelyContinuousOnInterval h a' b' :=
      hL.comp_absolutelyContinuousOnInterval hfAC
    refine const_mul_eVariationOn_le_ae hab' hhAC ?_
    filter_upwards [hg, ae_differentiableAt_of_absolutelyContinuous hfAC] with r hr hdr hrI
    have hr₀ : r ∈ Ioc a₀ b₀ :=
      ⟨((le_max_right _ _).trans ha').trans_lt hrI.1, hrI.2.trans (hb'.trans (min_le_right _ _))⟩
    have hrU : r ∈ uIcc a' b' := by rw [uIcc_of_le hab']; exact Ioc_subset_Icc_self hrI
    have hD : HasDerivAt h (((deriv f r).im : ℝ) : ℂ) r := by
      have := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt r
        (hdr hrU).hasDerivAt
      exact this
    rw [hD.deriv, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact hr hr₀
  calc K * ENNReal.ofReal |(f b).im - (f a).im| ≤ K * eVariationOn h (Icc a b) := by
        gcongr
        have := eVariationOn.edist_le h (s := Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        rw [edist_dist, Complex.dist_eq, hh] at this
        simp only at this
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at this
        exact this
    _ ≤ ∫⁻ r in Ioc a b, g r := hvar

/-- **The transverse displacement of a curve piece** (L6(e), `δ_n`): combining the pointwise penalty
in flow-box coordinates (`penalty_flowCoord_le`, with the stretch-form data allowed to vary from
point to point) and the integration `const_mul_abs_im_sub_le_of_locAC`:
`ε c₀ e^{2t} |Δ Im (Zc ∘ c)| ≤ ∫ ρ_A(c) |c'|`. -/
theorem transverse_le_lintegral {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : Y → ℂ → ℝ≥0∞} {F : ℂ → Y}
    {c : ℝ → ℂ} (hc : ∀ r, HasDerivAt c (deriv c r) r) {Zc : ℂ → ℂ} {t ε c₀ : ℝ} (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (hc₀ : 0 ≤ c₀) {a b a₀ b₀ : ℝ} (hab : a ≤ b) (ha₀ : a₀ < a) (hb₀ : b < b₀)
    (hloc : ∀ θ ∈ Icc a b, ∃ c₁ d₁ : ℝ, c₁ < θ ∧ θ < d₁ ∧
      AbsolutelyContinuousOnInterval (Zc ∘ c) c₁ d₁)
    (hdata : ∀ᵐ r : ℝ, r ∈ Ioc a₀ b₀ → ∃ (N g : ℂ → ℂ) (n g' σ κ : ℂ),
      (fun z' => chartAt ℂ (F (c r)) (F z')) =ᶠ[𝓝 (c r)] N ∘ unstretch t ∘ g ∧
      HasDerivAt N n (unstretch t (g (c r))) ∧ HasDerivAt g g' (c r) ∧
      ENNReal.ofReal ε * bgDensity ψ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))) ≤
        ρ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))) ∧
      c₀ ≤ bgCoeff ψ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))) * ‖n‖ ∧
      (σ = 1 ∨ σ = -1) ∧ ∀ᶠ z' in 𝓝 (c r), Zc z' = σ * unstretch t (g z') + κ) :
    ENNReal.ofReal (ε * c₀ * Real.exp (2 * t)) * ENNReal.ofReal |(Zc (c b)).im - (Zc (c a)).im| ≤
      ∫⁻ r in Ioc a b, annulusCoeff ρ F (c r) * ‖deriv c r‖ₑ := by
  have := const_mul_abs_im_sub_le_of_locAC (f := Zc ∘ c) hab ha₀ hb₀ hloc
    (K := ENNReal.ofReal (ε * c₀ * Real.exp (2 * t)))
    (g := fun r => annulusCoeff ρ F (c r) * ‖deriv c r‖ₑ) (by
      filter_upwards [hdata] with r hr hrI
      obtain ⟨N, g, n, g', σ, κ, hΦ, hN, hg, hρ, hσn, hσ, hZ⟩ := hr hrI
      have h := penalty_flowCoord_le hψ (hc r) ht hΦ hN hg hε hρ hσn hσ hZ
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine le_trans (le_of_eq ?_) h
      congr 1; ring)
  simpa using this
end Thurston
