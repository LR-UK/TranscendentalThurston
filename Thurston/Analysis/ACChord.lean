module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! # Chords of absolutely continuous planar curves (Q0002 step L4(b))

An absolutely continuous `f : ℝ → ℂ` satisfies `|f t - f s| ≤ ∫_{(s,t]} |f'|`.

**Proof.** Let `u` be the unit direction of `f t - f s`. The real function `g = Re(ū f)` is
absolutely continuous (Lipschitz image), and `f` is differentiable a.e. (its real and imaginary
parts are). Where `f` is differentiable, `g' = Re(ū f')`, so `|g'| ≤ |f'|`. Mathlib's fundamental
theorem of calculus for absolutely continuous functions gives `|f t - f s| = g t - g s = ∫ g'`.

* `ofReal_norm_sub_le_lintegral_deriv`.
-/

open Set MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Thurston

/-- An absolutely continuous planar function is differentiable almost everywhere. -/
theorem ae_differentiableAt_of_absolutelyContinuous {f : ℝ → ℂ} {s t : ℝ}
    (hf : AbsolutelyContinuousOnInterval f s t) :
    ∀ᵐ r : ℝ, r ∈ uIcc s t → DifferentiableAt ℝ f r := by
  have hre := (reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf).ae_differentiableAt
  have him := (imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf).ae_differentiableAt
  filter_upwards [hre, him] with r h1 h2 hr
  have e : f = fun r => ((reCLM ∘ f) r : ℂ) + ((imCLM ∘ f) r : ℂ) * I := by
    funext r; simp [re_add_im]
  rw [e]
  exact (ofRealCLM.differentiableAt.comp r (h1 hr)).add
    ((ofRealCLM.differentiableAt.comp r (h2 hr)).mul_const I)

/-- **Chord bound for absolutely continuous planar curves.** -/
theorem ofReal_norm_sub_le_lintegral_deriv {f : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t) :
    ENNReal.ofReal ‖f t - f s‖ ≤ ∫⁻ r in Ioc s t, ‖deriv f r‖ₑ := by
  by_cases h0 : f t - f s = 0
  · simp [h0]
  set Δ := f t - f s with hΔ
  have hΔn : (‖Δ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  set u : ℂ := Δ / ‖Δ‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  set L : ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj u)) with hL
  have hLapp : ∀ z, L z = (conj u * z).re := fun z => rfl
  have hLle : ∀ z, |L z| ≤ ‖z‖ := fun z => by
    rw [hLapp]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, hu1, one_mul]
  set g : ℝ → ℝ := L ∘ f with hg
  have hgac : AbsolutelyContinuousOnInterval g s t := L.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hgd : ∀ᵐ r : ℝ, r ∈ uIcc s t → |deriv g r| ≤ ‖deriv f r‖ := by
    filter_upwards [ae_differentiableAt_of_absolutelyContinuous hf] with r hr hrI
    have hd : HasDerivAt g (L (deriv f r)) r :=
      L.hasFDerivAt.comp_hasDerivAt r (hr hrI).hasDerivAt
    rw [hd.deriv]
    exact hLle _
  have hval : g t - g s = ‖Δ‖ := by
    have : g t - g s = L Δ := by simp only [hg, Function.comp, hΔ, map_sub]
    rw [this, hLapp, hu, map_div₀, conj_ofReal, div_mul_eq_mul_div, mul_comm, mul_conj,
      normSq_eq_norm_sq, ← ofReal_div, ofReal_re]
    field_simp
  have hmeas : AEStronglyMeasurable (deriv g) (volume.restrict (Ioc s t)) :=
    (measurable_deriv g).aestronglyMeasurable
  calc ENNReal.ofReal ‖Δ‖
      = ENNReal.ofReal (∫ r in s..t, deriv g r) := by rw [hgac.integral_deriv_eq_sub, hval]
    _ ≤ ENNReal.ofReal (∫ r in s..t, |deriv g r|) :=
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
          (intervalIntegral.abs_integral_le_integral_abs hst))
    _ = ENNReal.ofReal ((∫⁻ r in Ioc s t, ‖deriv g r‖ₑ).toReal) := by
        rw [intervalIntegral.integral_of_le hst, ← integral_norm_eq_lintegral_eNorm hmeas]
        simp only [Real.norm_eq_abs]
    _ ≤ ∫⁻ r in Ioc s t, ‖deriv g r‖ₑ := ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ r in Ioc s t, ‖deriv f r‖ₑ := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
        filter_upwards [hgd] with r hr hrI
        have := hr (Ioc_subset_Icc_self.trans (Icc_subset_uIcc) hrI)
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal this


/-- **Horizontal variation of an absolutely continuous planar curve** (step L6(d)):
`|Re f t - Re f s| ≤ ∫_{(s,t]} |Re f'|`. -/
theorem ofReal_abs_re_sub_le_lintegral {f : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t) :
    ENNReal.ofReal |(f t).re - (f s).re| ≤ ∫⁻ r in Ioc s t, ENNReal.ofReal |(deriv f r).re| := by
  set g : ℝ → ℝ := reCLM ∘ f with hg
  have hgac : AbsolutelyContinuousOnInterval g s t :=
    reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hgd : ∀ᵐ r : ℝ, r ∈ uIcc s t → deriv g r = (deriv f r).re := by
    filter_upwards [ae_differentiableAt_of_absolutelyContinuous hf] with r hr hrI
    have hd : HasDerivAt g (reCLM (deriv f r)) r :=
      reCLM.hasFDerivAt.comp_hasDerivAt r (hr hrI).hasDerivAt
    rw [hd.deriv]; rfl
  have hmeas : AEStronglyMeasurable (deriv g) (volume.restrict (Ioc s t)) :=
    (measurable_deriv g).aestronglyMeasurable
  calc ENNReal.ofReal |(f t).re - (f s).re|
      = ENNReal.ofReal |∫ r in s..t, deriv g r| := by rw [hgac.integral_deriv_eq_sub]; rfl
    _ ≤ ENNReal.ofReal (∫ r in s..t, |deriv g r|) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hst)
    _ = ENNReal.ofReal ((∫⁻ r in Ioc s t, ‖deriv g r‖ₑ).toReal) := by
        rw [intervalIntegral.integral_of_le hst, ← integral_norm_eq_lintegral_eNorm hmeas]
        simp only [Real.norm_eq_abs]
    _ ≤ ∫⁻ r in Ioc s t, ‖deriv g r‖ₑ := ENNReal.ofReal_toReal_le
    _ = ∫⁻ r in Ioc s t, ENNReal.ofReal |(deriv f r).re| := by
        refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
        filter_upwards [hgd] with r hr hrI
        rw [hr (Ioc_subset_Icc_self.trans Icc_subset_uIcc hrI), ← ofReal_norm, Real.norm_eq_abs]

/-- **Variation of an absolutely continuous planar curve** (flat length, step L6(g)):
`eVariationOn f [a, b] ≤ ∫_{(a,b]} |f'|`. -/
theorem eVariationOn_le_lintegral_deriv {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    eVariationOn f (Icc a b) ≤ ∫⁻ r in Ioc a b, ‖deriv f r‖ₑ := by
  refine iSup_le fun P => ?_
  obtain ⟨n, u, hum, hus⟩ := P
  have hpiece : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤ ∫⁻ r in Ioc (u i) (u (i + 1)), ‖deriv f r‖ₑ :=
    fun i => by
      have hle : u i ≤ u (i + 1) := hum i.le_succ
      rw [edist_dist, dist_eq_norm]
      refine ofReal_norm_sub_le_lintegral_deriv hle (hf.mono ?_)
      rw [uIcc_of_le hle, uIcc_of_le hab]
      exact Icc_subset_Icc (hus i).1 (hus (i + 1)).2
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin n => Ioc (u i) (u (i + 1))) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun r hri hrj => ?_
    have h1 : u ((i : ℕ) + 1) ≤ u (j : ℕ) := hum (Nat.succ_le_of_lt hlt)
    exact absurd (hri.2.trans h1) (not_le.2 hrj.1)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ∫⁻ r in Ioc (u i) (u (i + 1)), ‖deriv f r‖ₑ :=
        Finset.sum_le_sum fun i _ => hpiece i
    _ = ∑ i : Fin n, ∫⁻ r in Ioc (u i) (u (i + 1)), ‖deriv f r‖ₑ :=
        (Fin.sum_univ_eq_sum_range (fun i => ∫⁻ r in Ioc (u i) (u (i + 1)), ‖deriv f r‖ₑ) n).symm
    _ = ∫⁻ r in ⋃ i : Fin n, Ioc (u i) (u (i + 1)), ‖deriv f r‖ₑ := by
        rw [lintegral_iUnion (fun i => measurableSet_Ioc) hdisj, tsum_fintype]
    _ ≤ ∫⁻ r in Ioc a b, ‖deriv f r‖ₑ :=
        lintegral_mono_set (iUnion_subset fun i => Ioc_subset_Ioc (hus i).1 (hus (i + 1)).2)


/-- **Integrated horizontal bound** (step L6(d)): if `K |Re f'| ≤ g` a.e. on `(s, t]`, then
`K |Re f(t) - Re f(s)| ≤ ∫_{(s,t]} g`. With `K = ε c e^{2t}` and `g = ρ_A |c'|` (horizontal
penalty) this bounds the horizontal displacement of a circle piece by `e^{-2t}/(ε c)` times its
length. -/
theorem const_mul_abs_re_sub_le_lintegral {f : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t) {K : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ r : ℝ, r ∈ Ioc s t → K * ENNReal.ofReal |(deriv f r).re| ≤ g r) :
    K * ENNReal.ofReal |(f t).re - (f s).re| ≤ ∫⁻ r in Ioc s t, g r :=
  calc K * ENNReal.ofReal |(f t).re - (f s).re|
      ≤ K * ∫⁻ r in Ioc s t, ENNReal.ofReal |(deriv f r).re| := by
        gcongr; exact ofReal_abs_re_sub_le_lintegral hst hf
    _ ≤ ∫⁻ r in Ioc s t, K * ENNReal.ofReal |(deriv f r).re| := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ r in Ioc s t, g r := setLIntegral_mono_ae' measurableSet_Ioc hg

/-- **Flat length from a pointwise bound**: if `K |f'| ≤ g` on `(a, b]`, then
`K · eVariationOn f [a, b] ≤ ∫_{(a,b]} g`. -/
theorem const_mul_eVariationOn_le {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) {K : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : ∀ r ∈ Ioc a b, K * ‖deriv f r‖ₑ ≤ g r) :
    K * eVariationOn f (Icc a b) ≤ ∫⁻ r in Ioc a b, g r :=
  calc K * eVariationOn f (Icc a b) ≤ K * ∫⁻ r in Ioc a b, ‖deriv f r‖ₑ := by
        gcongr; exact eVariationOn_le_lintegral_deriv hab hf
    _ ≤ ∫⁻ r in Ioc a b, K * ‖deriv f r‖ₑ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ r in Ioc a b, g r := setLIntegral_mono' measurableSet_Ioc hg

/-- **Winding lower bound** (step L6(g)): a strip lift with `ζ b = ζ a + n ℓ`, `n ≠ 0`, has flat
variation at least `ℓ`. -/
theorem le_eVariationOn_of_winding {ζ : ℝ → ℂ} {a b ℓ : ℝ} (hab : a ≤ b) (hℓ : 0 ≤ ℓ) {n : ℤ}
    (hn : n ≠ 0) (hw : ζ b = ζ a + n * ℓ) : ENNReal.ofReal ℓ ≤ eVariationOn ζ (Icc a b) := by
  refine le_trans ?_ (eVariationOn.edist_le ζ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  rw [edist_dist, dist_eq_norm, ← norm_neg, neg_sub, hw, add_sub_cancel_left, norm_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
    rw [norm_intCast]; exact_mod_cast Int.one_le_abs hn
  have h2 : ‖((ℓ : ℝ) : ℂ)‖ = ℓ := by rw [norm_real, Real.norm_of_nonneg hℓ]
  rw [h2]
  nlinarith

/-- **Variation bounds pass to pointwise limits** (lower semicontinuity of flat variation, step
L6(g)). -/
theorem eVariationOn_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ζs : ι → ℝ → ℂ}
    {ζ : ℝ → ℂ} {s : Set ℝ} (hlim : ∀ r ∈ s, Filter.Tendsto (fun i => ζs i r) l (nhds (ζ r)))
    {L : ℝ≥0∞} (hL : ∀ᶠ i in l, eVariationOn (ζs i) s ≤ L) : eVariationOn ζ s ≤ L := by
  by_contra h
  push Not at h
  obtain ⟨i, hi1, hi2⟩ := (hL.and (eVariationOn.lowerSemicontinuous_aux hlim h)).exists
  exact absurd hi1 (not_le.2 hi2)

/-- **Local absolute continuity after a map with a strict derivative** (step L6(d)(iii), the
natural-coordinate lift `ζ ∘ F ∘ c = Λ ∘ (φ ∘ F ∘ c)` with `Λ` holomorphic): if `h` is absolutely
continuous on `[c₀, d₀] ∋ θ₀` (interior) and `Λ` has a strict derivative at `h θ₀`, then `Λ ∘ h` is
absolutely continuous on a closed interval around `θ₀` (`Λ` is Lipschitz near `h θ₀`). -/
theorem exists_locAC_comp {Λ : ℂ → ℂ} {L : ℂ} {h : ℝ → ℂ} {c₀ d₀ θ₀ : ℝ} (hc₀ : c₀ < θ₀)
    (hd₀ : θ₀ < d₀) (hAC : AbsolutelyContinuousOnInterval h c₀ d₀)
    (hΛ : HasStrictDerivAt Λ L (h θ₀)) :
    ∃ c₁ d₁ : ℝ, c₁ < θ₀ ∧ θ₀ < d₁ ∧ AbsolutelyContinuousOnInterval (Λ ∘ h) c₁ d₁ := by
  obtain ⟨K, s, hsn, hLip⟩ := hΛ.hasStrictFDerivAt.exists_lipschitzOnWith
  have hcd0 : c₀ ≤ d₀ := hc₀.le.trans hd₀.le
  have hhc : ContinuousAt h θ₀ := by
    have hco := hAC.continuousOn
    rw [uIcc_of_le hcd0] at hco
    exact hco.continuousAt (Icc_mem_nhds hc₀ hd₀)
  have hev : ∀ᶠ θ in nhds θ₀, θ ∈ Ioo c₀ d₀ ∧ h θ ∈ s :=
    Filter.Eventually.and (Ioo_mem_nhds hc₀ hd₀) (hhc.tendsto.eventually hsn)
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ θ ∈ Icc (θ₀ - ε / 2) (θ₀ + ε / 2), θ ∈ Ioo c₀ d₀ ∧ h θ ∈ s := fun θ hθ => hP (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
  have hcd : θ₀ - ε / 2 ≤ θ₀ + ε / 2 := by linarith
  refine ⟨θ₀ - ε / 2, θ₀ + ε / 2, by linarith, by linarith, ?_⟩
  have hsub : uIcc (θ₀ - ε / 2) (θ₀ + ε / 2) ⊆ uIcc c₀ d₀ := by
    rw [uIcc_of_le hcd, uIcc_of_le hcd0]
    exact Icc_subset_Icc (hmem _ ⟨le_rfl, hcd⟩).1.1.le (hmem _ ⟨hcd, le_rfl⟩).1.2.le
  have hmaps : MapsTo h (uIcc (θ₀ - ε / 2) (θ₀ + ε / 2)) s := fun θ hθ => by
    rw [uIcc_of_le hcd] at hθ; exact (hmem θ hθ).2
  exact hLip.comp_absolutelyContinuousOnInterval hmaps (hAC.mono hsub)

/-- **Integrated transverse bound, imaginary part** (L6(d) in the rotated convention, where the
penalty is on `Im`): if `K |Im f'| ≤ g` a.e. on `(s, t]`, then `K |Im f(t) - Im f(s)| ≤ ∫ g`. -/
theorem const_mul_abs_im_sub_le_lintegral {f : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t) {K : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ r : ℝ, r ∈ Ioc s t → K * ENNReal.ofReal |(deriv f r).im| ≤ g r) :
    K * ENNReal.ofReal |(f t).im - (f s).im| ≤ ∫⁻ r in Ioc s t, g r := by
  set h : ℝ → ℂ := fun r => (-I) * f r with hh
  have hre : ∀ w : ℂ, ((-I) * w).re = w.im := fun w => by simp
  have hac : AbsolutelyContinuousOnInterval h s t := by
    have := hf.const_smul (-I)
    simpa [smul_eq_mul, hh] using this
  have hd : ∀ r, deriv h r = (-I) * deriv f r := fun r =>
    congrFun (deriv_const_mul_field' (-I)) r
  have := const_mul_abs_re_sub_le_lintegral hst hac (g := g) (by
    filter_upwards [hg] with r hr hrI
    rw [hd, hre]; exact hr hrI)
  simpa [hh, hre] using this

/-- **Local absolute continuity through a locally analytic expression** (L6(e)): if `h` is absolutely
continuous on `[c₀, d₀] ∋ θ₀` (interior), `Λ` is analytic at `h θ₀`, and `Zc (c θ) = Λ (h θ)` near
`θ₀`, then `Zc ∘ c` is absolutely continuous on a closed interval around `θ₀`. -/
theorem exists_locAC_of_eventuallyEq {h : ℝ → ℂ} {c₀ d₀ θ₀ : ℝ} (hc₀ : c₀ < θ₀)
    (hd₀ : θ₀ < d₀) (hAC : AbsolutelyContinuousOnInterval h c₀ d₀) {Λ' : ℂ → ℂ}
    (hΛ : AnalyticAt ℂ Λ' (h θ₀)) {Zc' : ℂ → ℂ} {c' : ℝ → ℂ}
    (heq : ∀ᶠ θ in nhds θ₀, Zc' (c' θ) = Λ' (h θ)) :
    ∃ c₁ d₁ : ℝ, c₁ < θ₀ ∧ θ₀ < d₁ ∧ AbsolutelyContinuousOnInterval (Zc' ∘ c') c₁ d₁ := by
  obtain ⟨c₁, d₁, hc₁, hd₁, hAC'⟩ := exists_locAC_comp hc₀ hd₀ hAC hΛ.hasStrictDerivAt
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 heq
  set c₂ := max c₁ (θ₀ - ε / 2) with hc₂
  set d₂ := min d₁ (θ₀ + ε / 2) with hd₂
  have hc₂θ : c₂ < θ₀ := max_lt hc₁ (by linarith)
  have hd₂θ : θ₀ < d₂ := lt_min hd₁ (by linarith)
  have hcd : c₂ ≤ d₂ := hc₂θ.le.trans hd₂θ.le
  refine ⟨c₂, d₂, hc₂θ, hd₂θ, ?_⟩
  have hsub : uIcc c₂ d₂ ⊆ uIcc c₁ d₁ := by
    rw [uIcc_of_le hcd, uIcc_of_le (hc₁.le.trans hd₁.le)]
    exact Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine (hAC'.mono hsub).congr fun θ hθ => ?_
  rw [uIcc_of_le hcd] at hθ
  have : dist θ θ₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, le_max_right c₁ (θ₀ - ε / 2),
      min_le_right d₁ (θ₀ + ε / 2)]
  exact (hP this).symm
end Thurston
