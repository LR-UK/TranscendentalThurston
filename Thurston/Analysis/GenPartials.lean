module

public import LiZhongQC.Ch01.S09_AnalyticProperties
public import TauCeti.Analysis.Sobolev.WeakDeriv.Local
public import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

@[expose] public section

/-! # Li–Zhong's generalized partial derivatives are Tau Ceti weak derivatives

Li–Zhong (§9, Definition 9.2) call `g`, `h` the `L_p` **generalized partial derivatives** of `f`
in `D` (`LiZhongQC.HasGenPartials f g h D p`) when:
* `g` and `h` are `L_p` on compact subsets of `D`;
* some `C¹` functions `fₙ` converge to `f` locally uniformly in `D`;
* the partial derivatives `∂ₓ fₙ = Dfₙ(1)` and `∂ᵧ fₙ = Dfₙ(i)` converge to `g`, `h` in `L_p` on
  compact subsets.

For `p ≥ 1` this makes `v ↦ (Re v) g + (Im v) h` a weak Fréchet derivative of `f` on `D` in Tau
Ceti's sense (`TauCeti.HasWeakFDerivOn`, integration by parts against test functions):
`hasWeakFDerivOn_of_hasGenPartials`. The proof checks the identity on relatively compact
subdomains and passes to the `L¹` limit of the classical derivatives of the `fₙ`.

This is the bridge between Li–Zhong's analytic results about quasiconformal maps (§10:
`thm10_2_genHomeoSolution_of_isKQC`, which yields `L²` generalized partials) and the
weak-derivative form used for conformality almost everywhere and Tau Ceti's Weyl lemma.
-/

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace Thurston

/-- The real-linear map `v ↦ (Re v) g z + (Im v) h z` with partial derivatives `g z`, `h z`. -/
noncomputable def partialsCLM (g h : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (g z) + Complex.imCLM.smulRight (h z)

theorem partialsCLM_apply (g h : ℂ → ℂ) (z v : ℂ) :
    partialsCLM g h z v = v.re • g z + v.im • h z := rfl

theorem partialsCLM_one (g h : ℂ → ℂ) (z : ℂ) : partialsCLM g h z 1 = g z := by
  simp [partialsCLM_apply]

theorem partialsCLM_I (g h : ℂ → ℂ) (z : ℂ) : partialsCLM g h z Complex.I = h z := by
  simp [partialsCLM_apply]

/-- A real-linear map of `ℂ` is controlled by its two partial derivatives. -/
theorem norm_clm_le_apply_one_add_apply_I (A : ℂ →L[ℝ] ℂ) : ‖A‖ ≤ ‖A 1‖ + ‖A Complex.I‖ := by
  refine A.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  calc ‖A v‖ = ‖(v.re : ℝ) • A 1 + (v.im : ℝ) • A Complex.I‖ := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
    _ ≤ |v.re| * ‖A 1‖ + |v.im| * ‖A Complex.I‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖A 1‖ + ‖v‖ * ‖A Complex.I‖ := by
        gcongr
        · exact Complex.abs_re_le_norm v
        · exact Complex.abs_im_le_norm v
    _ = (‖A 1‖ + ‖A Complex.I‖) * ‖v‖ := by ring

/-- **Li–Zhong's `L_p` generalized partials (`p ≥ 1`) are a Tau Ceti weak derivative.** -/
theorem hasWeakFDerivOn_of_hasGenPartials {f g h : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : LiZhongQC.HasGenPartials f g h D p) :
    TauCeti.HasWeakFDerivOn volume ⟨D, hD⟩ f (partialsCLM g h) := by
  obtain ⟨hint, fn, hC1, hunif, hconv⟩ := hf
  have hfc : ContinuousOn f D :=
    hunif.continuousOn (Frequently.of_forall fun n => (hC1 n).continuousOn)
  rw [TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVD
  set K := closure (V : Set ℂ) with hK
  have hKm : MeasurableSet K := isClosed_closure.measurableSet
  have hμK : volume K ≠ ⊤ := hVc.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hμK
  have hVK : (V : Set ℂ) ⊆ K := subset_closure
  -- integrability of the limits on `V`
  have hgK : IntegrableOn g K volume := ((hint K hVD hVc).1).integrable hp
  have hhK : IntegrableOn h K volume := ((hint K hVD hVc).2).integrable hp
  refine TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (u := fn)
    (U := fun n => fderiv ℝ (fn n)) ?_ ?_ ?_ ?_ ?_
  · exact (hfc.mono (hVK.trans hVD)).locallyIntegrableOn V.isOpen.measurableSet
  · intro v
    have : IntegrableOn (fun x => partialsCLM g h x v) K volume := by
      simp only [partialsCLM_apply]
      exact (hgK.smul v.re).add (hhK.smul v.im)
    exact (this.mono_set hVK).locallyIntegrableOn
  · intro n
    exact ((hC1 n).mono (hVK.trans hVD)).hasWeakFDerivOn_fderiv (Ω := V)
  · -- uniform convergence on the compact closure
    have hKunif : TendstoUniformlyOn fn f atTop K :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hVc).1 (hunif.mono hVD)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hμK hε.ne'
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hKunif δ (by exact_mod_cast hδ)] with n hn
    calc ∫⁻ x in (V : Set ℂ), ‖fn n x - f x‖ₑ
        ≤ ∫⁻ _ in (V : Set ℂ), (δ : ℝ≥0∞) := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, ← dist_eq_norm, dist_comm]
          exact (hn x (hVK hx)).le
      _ = δ * volume (V : Set ℂ) := setLIntegral_const _ _
      _ ≤ δ * volume K := by gcongr
      _ ≤ ε := hδε.le
  · -- `L_p` convergence of the partials on the compact closure gives `L¹` convergence on `V`
    set a : ℕ → ℂ → ℂ := fun n z => fderiv ℝ (fn n) z 1 - g z
    set b : ℕ → ℂ → ℂ := fun n z => fderiv ℝ (fn n) z Complex.I - h z
    have hfd : ∀ n, ContinuousOn (fderiv ℝ (fn n)) K := fun n =>
      ((hC1 n).continuousOn_fderiv_of_isOpen hD le_rfl).mono hVD
    have ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict K) := fun n =>
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn (hfd n)
        |>.aestronglyMeasurable hKm).sub (hint K hVD hVc).1.aestronglyMeasurable
    have hb : ∀ n, AEStronglyMeasurable (b n) (volume.restrict K) := fun n =>
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn (hfd n)
        |>.aestronglyMeasurable hKm).sub (hint K hVD hVc).2.aestronglyMeasurable
    set C : ℝ≥0∞ := (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
    have hC : C ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg
      · have : 1 / p.toReal ≤ 1 := by
          rcases eq_or_ne p ⊤ with rfl | hpt
          · simp
          · have h1 : 1 ≤ p.toReal := by
              rw [← ENNReal.toReal_one]
              exact ENNReal.toReal_mono hpt hp
            exact div_le_one_of_le₀ h1 (by linarith)
        simp only [ENNReal.toReal_one, div_one]
        linarith
      · rw [Measure.restrict_apply_univ]
        exact hμK
    have hbound : ∀ n, ∫⁻ x in (V : Set ℂ), ‖fderiv ℝ (fn n) x - partialsCLM g h x‖ₑ ≤
        eLpNorm (a n) p (volume.restrict K) * C + eLpNorm (b n) p (volume.restrict K) * C := by
      intro n
      calc ∫⁻ x in (V : Set ℂ), ‖fderiv ℝ (fn n) x - partialsCLM g h x‖ₑ
          ≤ ∫⁻ x in K, (‖a n x‖ₑ + ‖b n x‖ₑ) := by
            refine (lintegral_mono fun x => ?_).trans (lintegral_mono_set hVK)
            have h1 := norm_clm_le_apply_one_add_apply_I (fderiv ℝ (fn n) x - partialsCLM g h x)
            simp only [sub_apply, partialsCLM_one, partialsCLM_I] at h1
            simp only [a, b, ← ofReal_norm]
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal h1
        _ = (∫⁻ x in K, ‖a n x‖ₑ) + ∫⁻ x in K, ‖b n x‖ₑ :=
            lintegral_add_left' (ha n).eNorm _
        _ = eLpNorm (a n) 1 (volume.restrict K) + eLpNorm (b n) 1 (volume.restrict K) := by
            rw [eLpNorm_one_eq_lintegral_eNorm (ha n), eLpNorm_one_eq_lintegral_eNorm (hb n)]
        _ ≤ _ := add_le_add (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (ha n))
            (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hb n))
    have hlim : Tendsto (fun n => eLpNorm (a n) p (volume.restrict K) * C +
        eLpNorm (b n) p (volume.restrict K) * C) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const (hconv K hVD hVc).1 (Or.inr hC)
      have h2 := ENNReal.Tendsto.mul_const (hconv K hVD hVc).2 (Or.inr hC)
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hbound

end Thurston
