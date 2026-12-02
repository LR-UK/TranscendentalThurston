module

public import Thurston.Analysis.RoydenGlueing
public import Thurston.Analysis.QCBridge
public import LiZhongQC.Ch01.S10_AnalyticDefinition

@[expose] public section

/-! # Royden's glueing lemma, analytic form

**Royden's glueing lemma** (Bers, attributing it to Royden; Rempe, Acta Math. 2009,
Proposition 2.10), here with the identity as the reference map:
* let `g` be continuous on the open set `Ω`, and the identity on `Ω ∖ U` for an open `U ⊆ Ω`;
* let `g` be `K`-quasiconformal on `U` in Li–Zhong's geometric sense.

Then `g` is `(K - 1)/(K + 1)`-quasiregular on `Ω` in the analytic sense
(`Thurston.isQuasiregularOn_of_glueing`). Since `Dg = I` almost everywhere off `U`, the set
`Ω ∖ U`, even of positive area, adds nothing to the dilatation.

Concluding that `g` is geometrically `K`-quasiconformal on `Ω` additionally needs analytic ⇒
geometric (Li–Zhong §13): see `Thurston.Analysis.RoydenGeometric`.

**Proof.**
* Li–Zhong's §9 gives `L²` partials and the area inequality `∫_σ J_g ≤ |g(σ)|`.
* Together with `|∂̄g| ≤ k|∂g|` a.e. this bounds `∫_{U ∩ C} ‖Dg‖²` by `4K |g(C)|` on compact
  `C ⊆ Ω`.
* The Sobolev core `hasWeakFDerivOn_of_eq_zero_off`, applied to `u = g - id`, gives the weak
  derivative on `Ω`.
-/

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace Thurston

/-- The real inequality behind the area estimate: if `0 ≤ t ≤ k s` with `k = (K-1)/(K+1)`,
then `(s + t)² ≤ K (s² - t²)`. -/
theorem sq_add_le_mul_sub_sq {K s t : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hts : t ≤ (K - 1) / (K + 1) * s) : (s + t) ^ 2 ≤ K * (s ^ 2 - t ^ 2) := by
  have hK1 : 0 < K + 1 := by linarith
  have h : t * (K + 1) ≤ s * (K - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK1] at hts
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h (add_nonneg hs ht)]

/-- At a point of real differentiability, the classical partials bound the operator norm by
`2 (|∂g| + |∂̄g|)`. -/
theorem norm_partialsCLM_le_of_differentiableAt {g : ℂ → ℂ} {z : ℂ} (hz : DifferentiableAt ℝ g z) :
    ‖partialsCLM (LiZhongQC.partialX g) (LiZhongQC.partialY g) z‖ ≤
      2 * (‖LiZhongQC.dz g z‖ + ‖LiZhongQC.dzbar g z‖) := by
  refine (norm_partialsCLM_le _ _ z).trans ?_
  rw [LiZhongQC.partialX_eq_of_differentiableAt hz, LiZhongQC.partialY_eq_of_differentiableAt hz,
    LiZhongQC.fderiv_eq_dz_dzbar hz, LiZhongQC.fderiv_eq_dz_dzbar hz]
  have h1 : ‖LiZhongQC.dz g z * 1 + LiZhongQC.dzbar g z * (starRingEnd ℂ) 1‖ ≤
      ‖LiZhongQC.dz g z‖ + ‖LiZhongQC.dzbar g z‖ := by
    refine (norm_add_le _ _).trans ?_
    simp
  have h2 : ‖LiZhongQC.dz g z * Complex.I + LiZhongQC.dzbar g z * (starRingEnd ℂ) Complex.I‖ ≤
      ‖LiZhongQC.dz g z‖ + ‖LiZhongQC.dzbar g z‖ := by
    refine (norm_add_le _ _).trans ?_
    simp
  linarith

/-- **Royden's glueing lemma, analytic form.** -/
theorem isQuasiregularOn_of_glueing {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω) {g : ℂ → ℂ}
    (hg : ContinuousOn g Ω) (hid : ∀ x ∈ Ω, x ∉ U → g x = x) {K : ℝ}
    (hK : LiZhongQC.IsKQC g U K) : IsQuasiregularOn ((K - 1) / (K + 1)) Ω g := by
  have hU : IsOpen U := hK.1
  have hK1 : 1 ≤ K := hK.2.1
  have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  -- the weak derivative on `U` given by the classical partials
  set Dg := partialsCLM (LiZhongQC.partialX g) (LiZhongQC.partialY g) with hDgdef
  have hDg : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ g Dg :=
    hasWeakFDerivOn_of_hasGenPartials hU (by norm_num) (LiZhongQC.thm9_5_L2_derivatives hK).1
  -- the pointwise area bound `‖Dg‖² ≤ 4 K J` a.e. on `U`
  have hpt : ∀ᵐ z ∂(volume.restrict U),
      ‖Dg z‖ ^ 2 ≤ 4 * K * LiZhongQC.jacobian g z := by
    filter_upwards [LiZhongQC.thm9_3_differentiable_ae hK, LiZhongQC.thm9_6_cor2_jacobian_pos hK,
      (LiZhongQC.isKQC_maxDilatation_le hK).2] with z hd hJ hμ
    set s := ‖LiZhongQC.dz g z‖
    set t := ‖LiZhongQC.dzbar g z‖
    have hJ' : 0 < s ^ 2 - t ^ 2 := hJ
    have hs : 0 < s := by
      by_contra h
      push Not at h
      have : s = 0 := le_antisymm h (norm_nonneg _)
      nlinarith [norm_nonneg (LiZhongQC.dzbar g z)]
    have hts : t ≤ (K - 1) / (K + 1) * s := by
      have : ‖LiZhongQC.complexDilatation g z‖ = t / s := by
        rw [LiZhongQC.complexDilatation, norm_div]
      rw [this, div_le_iff₀ hs] at hμ
      linarith
    have h1 := norm_partialsCLM_le_of_differentiableAt hd
    have h2 := sq_add_le_mul_sub_sq hK1 hs.le (norm_nonneg _) hts
    have h3 : ‖Dg z‖ ^ 2 ≤ (2 * (s + t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hJdef : LiZhongQC.jacobian g z = s ^ 2 - t ^ 2 := rfl
    rw [hJdef]
    nlinarith
  -- local integrability of `1_U ‖Dg‖²` on `Ω`, via the area inequality
  have hsq : ∀ C ⊆ Ω, IsCompact C →
      ∫⁻ x in C, U.indicator (fun z => ENNReal.ofReal (‖Dg z‖ ^ 2)) x < ⊤ := by
    intro C hCΩ hC
    have hCm : MeasurableSet C := hC.isClosed.measurableSet
    have himg : volume (g '' C) < ⊤ := (hC.image_of_continuousOn (hg.mono hCΩ)).measure_lt_top
    rw [lintegral_indicator hU.measurableSet, Measure.restrict_restrict hU.measurableSet]
    calc ∫⁻ z in U ∩ C, ENNReal.ofReal (‖Dg z‖ ^ 2)
        ≤ ∫⁻ z in U ∩ C, ENNReal.ofReal (4 * K) * ENNReal.ofReal (LiZhongQC.jacobian g z) := by
          refine lintegral_mono_ae ?_
          refine (ae_restrict_of_ae_restrict_of_subset inter_subset_left hpt).mono fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal hz
      _ = ENNReal.ofReal (4 * K) * ∫⁻ z in U ∩ C, ENNReal.ofReal (LiZhongQC.jacobian g z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * K) * volume (g '' (U ∩ C)) := by
          gcongr
          exact LiZhongQC.lintegral_jacobian_le_volume_image hK
            (hU.measurableSet.inter hCm) inter_subset_left
      _ ≤ ENNReal.ofReal (4 * K) * volume (g '' C) := by
          gcongr
          exact inter_subset_right
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top himg
  -- the weak derivative of the identity
  have hId : ∀ V : Opens ℂ, TauCeti.HasWeakFDerivOn volume V (fun x : ℂ => x)
      (fun _ => ContinuousLinearMap.id ℝ ℂ) := by
    intro V
    have h : TauCeti.HasWeakFDerivOn volume V (id : ℂ → ℂ) (fderiv ℝ (id : ℂ → ℂ)) :=
      (contDiff_id (𝕜 := ℝ) (E := ℂ) (n := 1)).contDiffOn.hasWeakFDerivOn_fderiv
    have hf : fderiv ℝ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℝ ℂ :=
      funext fun _ => fderiv_id
    rw [hf] at h
    exact h
  set I₀ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ with hI₀
  have hI₀norm : ‖I₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- `u = g - id` vanishes off `U`
  set u : ℂ → ℂ := fun x => g x - x with hudef
  have hu : ContinuousOn u Ω := hg.sub continuousOn_id
  have hzero : ∀ x ∈ Ω, x ∉ U → u x = 0 := fun x hx hxU => by
    simp only [hudef, hid x hx hxU, sub_self]
  have hDu : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ u (fun x => Dg x - I₀) :=
    hDg.sub (hId _)
  have hDgm : AEStronglyMeasurable Dg (volume.restrict U) :=
    hDg.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hsqfin : ∀ C ⊆ Ω, IsCompact C → ∀ c : ℝ≥0∞, c ≠ ⊤ →
      ∫⁻ x in C, (c + U.indicator (fun z => ENNReal.ofReal (‖Dg z‖ ^ 2)) x) < ⊤ := by
    intro C hCΩ hC c hc
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hc.lt_top hC.measure_lt_top,
      hsq C hCΩ hC⟩
  have hDuint : LocallyIntegrableOn (U.indicator fun x => Dg x - I₀) Ω volume := by
    rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
    intro C hCΩ hC
    refine ⟨((aestronglyMeasurable_indicator_iff hU.measurableSet).2
      (hDgm.sub aestronglyMeasurable_const)).restrict, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hsqfin C hCΩ hC 2 (by norm_num))
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := norm_sub_le (Dg x) I₀
      nlinarith [norm_nonneg (Dg x)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ← ofReal_norm, norm_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  -- the Sobolev core of the glueing lemma
  have hcore := hasWeakFDerivOn_of_eq_zero_off hΩ hU hUΩ hu hzero hDu hDuint
  set S := U ∩ u ⁻¹' {0}ᶜ with hSdef
  have hSU : S ⊆ U := inter_subset_left
  set E : ℂ → ℂ →L[ℝ] ℂ := fun x => S.indicator (fun z => Dg z - I₀) x + I₀ with hEdef
  have hE : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ g E := by
    refine (hcore.add (hId _)).congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hudef, Pi.add_apply, sub_add_cancel]
  classical
  have hEeq : ∀ x, E x = if x ∈ S then Dg x else I₀ := fun x => by
    by_cases hx : x ∈ S
    · rw [hEdef]
      dsimp only
      rw [indicator_of_mem hx, sub_add_cancel]
      simp only [hx, ↓reduceIte]
    · rw [hEdef]
      dsimp only
      rw [indicator_of_notMem hx, zero_add]
      simp only [hx, ↓reduceIte]
  have hS : IsOpen S := (hu.mono hUΩ).isOpen_inter_preimage hU isOpen_compl_singleton
  refine ⟨hΩ, hg, E, hE, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
    intro C hCΩ hC
    have hEm : AEStronglyMeasurable E (volume.restrict C) := by
      refine (((aestronglyMeasurable_indicator_iff hS.measurableSet).2
        ((hDgm.mono_set hSU).sub aestronglyMeasurable_const)).add
          aestronglyMeasurable_const).restrict
    refine ⟨(hEm.norm.pow 2), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hsqfin C hCΩ hC 1 (by norm_num))
    dsimp only
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity), hEeq x]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      rw [indicator_of_mem (hSU hx)]
      exact le_add_self
    · simp only [hx, ↓reduceIte]
      calc ENNReal.ofReal (‖I₀‖ ^ 2) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg I₀])
        _ ≤ _ := le_self_add
  · obtain ⟨_hU2, -, D', hD', -, hineq'⟩ := isQuasiregularOn_of_isKQC hK
    have hae : Dg =ᵐ[volume.restrict U] D' := hDg.ae_eq hD'
    have hU' : ∀ᵐ x ∂(volume.restrict U),
        ‖(Dg x).complexAntilinearPart‖ ≤ (K - 1) / (K + 1) * ‖(Dg x).complexLinearPart‖ := by
      filter_upwards [hae, hineq'] with x hx hx'
      rw [hx]
      exact hx'
    have hU'' := (ae_restrict_iff' hU.measurableSet).1 hU'
    refine ae_restrict_of_ae (hU''.mono fun x hx => ?_)
    rw [hEeq x]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact hx (hSU hxS)
    · simp only [hxS, ↓reduceIte]
      have h0 : I₀.complexAntilinearPart = 0 :=
        ContinuousLinearMap.complexAntilinearPart_restrictScalars (ContinuousLinearMap.id ℂ ℂ)
      rw [h0, norm_zero]
      exact mul_nonneg hk0 (norm_nonneg _)

end Thurston
