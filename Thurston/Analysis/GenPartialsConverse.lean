module

public import Thurston.Analysis.GenPartials
public import LiZhongQC.Ch01.S10_AnalyticDefinition

@[expose] public section

/-! # Weak derivatives are generalized partials

The converse of `Thurston.hasWeakFDerivOn_of_hasGenPartials`: a function continuous on the open
set `Ω ⊆ ℂ`, with a Tau Ceti weak derivative `D` on `Ω` whose partials `D · 1`, `D · I` are locally
`L^p` (`1 ≤ p < ∞`), has `L^p` generalized partials `D · 1`, `D · I` in Li–Zhong's sense
(Definition 9.2, `LiZhongQC.HasGenPartials`).

**Proof.** Li–Zhong's proof of Lemma 9.2 (⇒) (`LiZhongQC.lemma9_2_genPartials_of_isACL`) with the
same approximations `fₙ = φₙ ⋆ (1_{Kₙ} f)` (`LiZhongQC.lemma92Approx`). Its only use of the
A.C.L. hypothesis is the integration by parts against the translated mollifier `w ↦ φₙ(z - w)`
(`LiZhongQC.fderiv_lemma92Approx_eq`). Here this identity is the definition of the weak
derivative, since `w ↦ φₙ(z - w)` is a test function supported in `Ω`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace Thurston

open LiZhongQC

/-- Integration by parts against the translated mollifier `w ↦ φₙ(z - w)`, from a weak
derivative, in the form used by `LiZhongQC.fderiv_lemma92Approx_eq`. -/
theorem integral_fderiv_lemma92Bump_smul_eq {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {D : ℂ → ℂ →L[ℝ] ℂ} (hD : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D) {n : ℕ} {z : ℂ}
    {δ : ℝ} (hn : 1 / ((n : ℝ) + 1) < δ) (hzΩ : closedBall z δ ⊆ Ω) (v : ℂ) :
    ∫ w in openRect (z.re - δ) (z.re + δ) (z.im - δ) (z.im + δ),
        fderiv ℝ (fun w => (lemma92Bump n).normed volume (z - w)) w v • f w =
      -∫ w in openRect (z.re - δ) (z.re + δ) (z.im - δ) (z.im + δ),
        (lemma92Bump n).normed volume (z - w) • D w v := by
  set φ := (lemma92Bump n).normed volume with hφ
  set ψ : ℂ → ℝ := fun w => φ (z - w) with hψdef
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  set S := openRect (z.re - δ) (z.re + δ) (z.im - δ) (z.im + δ) with hS
  have hSm : MeasurableSet S := by
    have e : S = Complex.re ⁻¹' Ioo (z.re - δ) (z.re + δ) ∩
        Complex.im ⁻¹' Ioo (z.im - δ) (z.im + δ) := by
      ext w
      simp [hS, openRect, and_assoc]
    rw [e]
    exact (measurableSet_Ioo.preimage Complex.measurable_re).inter
      (measurableSet_Ioo.preimage Complex.measurable_im)
  have hψs : ∀ w, ψ w ≠ 0 → dist w z < r := by
    intro w hw
    by_contra h
    rw [not_lt, dist_eq_norm, ← norm_neg, neg_sub] at h
    exact hw (lemma92Bump_normed_eq_zero h)
  have hts : tsupport ψ ⊆ closedBall z r :=
    closure_minimal (fun w hw => mem_closedBall.2 (hψs w hw).le) isClosed_closedBall
  have hBS : closedBall z r ⊆ S := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw' : ‖w - z‖ < δ := hw.trans_lt hn
    have h1 : |w.re - z.re| < δ := by
      rw [← Complex.sub_re]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hw'
    have h2 : |w.im - z.im| < δ := by
      rw [← Complex.sub_im]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hw'
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hψc : ContDiff ℝ ∞ ψ :=
    ((lemma92Bump n).contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id)
  have hψcs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall z r) fun w hw => by
      by_contra h
      exact hw (hts (subset_tsupport _ h))
  have htΩ : tsupport ψ ⊆ Ω := hts.trans ((closedBall_subset_closedBall hn.le).trans hzΩ)
  have hl := TauCeti.hasWeakFDerivOn_iff.1 hD v
  have key := (TauCeti.hasWeakLineDerivOn_iff hl.locallyIntegrableOn
    hl.locallyIntegrableOn_deriv).1 hl ψ hψc hψcs htΩ
  have hdiff : Differentiable ℝ ψ := hψc.differentiable (by simp)
  have hld : ∀ x, lineDeriv ℝ ψ x v = fderiv ℝ ψ x v := fun x => (hdiff x).lineDeriv_eq_fderiv
  simp only [hld] at key
  have h1 : ∫ w in S, fderiv ℝ ψ w v • f w = ∫ w, fderiv ℝ ψ w v • f w :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      have : fderiv ℝ ψ w = 0 := by
        by_contra h
        exact hw (hBS (hts (support_fderiv_subset (𝕜 := ℝ) h)))
      simp [this]
  have h2 : ∫ w in S, ψ w • D w v = ∫ w, ψ w • D w v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      have : ψ w = 0 := by
        by_contra h
        exact hw (hBS (mem_closedBall.2 (hψs w h).le))
      simp [this]
  calc _ = ∫ w, fderiv ℝ ψ w v • f w := h1
    _ = -∫ w, ψ w • D w v := key
    _ = _ := by rw [← h2]

/-- **Weak derivatives are generalized partials.** If `f` is continuous on the open set `Ω`, has
the Tau Ceti weak derivative `D` on `Ω`, and `D · 1`, `D · I` are `L^p` on compact subsets of `Ω`
(`1 ≤ p < ∞`), then `D · 1`, `D · I` are `L^p` generalized partial derivatives of `f` on `Ω` in
Li–Zhong's sense. -/
theorem hasGenPartials_of_hasWeakFDerivOn {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hf : ContinuousOn f Ω) {D : ℂ → ℂ →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D)
    (hloc : ∀ C ⊆ Ω, IsCompact C → MemLp (fun z => D z 1) p (volume.restrict C) ∧
      MemLp (fun z => D z Complex.I) p (volume.restrict C)) :
    HasGenPartials f (fun z => D z 1) (fun z => D z Complex.I) Ω p := by
  refine ⟨hloc, lemma92Approx Ω f, fun n => (contDiff_lemma92Approx hf n).contDiffOn,
    tendstoLocallyUniformlyOn_lemma92Approx hΩ hf, fun C hCΩ hC => ?_⟩
  obtain ⟨δ, hδ, hδΩ, hev⟩ := lemma92_eventually hΩ hC hCΩ
  have hKc : IsCompact (cthickening δ C) := hC.cthickening
  have hKΩ : cthickening δ C ⊆ Ω := (cthickening_mono (by linarith) C).trans hδΩ
  have hb : Tendsto (fun n => (lemma92Bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hball : ∀ z ∈ C, closedBall z δ ⊆ Ω := fun z hz w hw =>
    hKΩ (mem_cthickening_of_dist_le w z δ C hz (mem_closedBall.1 hw))
  have key : ∀ v : ℂ, MemLp (fun z => D z v) p (volume.restrict (cthickening δ C)) →
      Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (lemma92Approx Ω f n) z v - D z v) p
        (volume.restrict C)) atTop (𝓝 0) := by
    intro v hv
    have hG : MemLp ((cthickening δ C).indicator (fun z => D z v)) p volume :=
      (memLp_indicator_iff_restrict hKc.measurableSet.nullMeasurableSet).2 hv
    refine (tendsto_eLpNorm_convolution_normed_sub hb hp hp' hG hC.measure_lt_top.ne).congr' ?_
    filter_upwards [hev] with n hn
    obtain ⟨hnδ, hnK⟩ := hn
    refine eLpNorm_congr_ae ((ae_restrict_iff' hC.measurableSet).2
      (Eventually.of_forall fun z hz => ?_))
    beta_reduce
    rw [indicator_of_mem (self_subset_cthickening C hz),
      ← fderiv_lemma92Approx_eq hf hnδ hnK hz v
        (integral_fderiv_lemma92Bump_smul_eq hΩ hD hnδ (hball z hz) v)]
  exact ⟨key 1 (hloc _ hKΩ hKc).1, key Complex.I (hloc _ hKΩ hKc).2⟩

end Thurston
