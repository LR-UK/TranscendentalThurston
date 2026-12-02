module

public import Thurston.Analysis.Truncation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Local
public import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

@[expose] public section

/-! # The Sobolev core of Royden's glueing lemma

**Royden's glueing lemma** (Bers, attributing it to Royden; Rempe, *Rigidity of escaping dynamics
for transcendental entire functions*, Acta Math. 2009, Proposition 2.10): a homeomorphism that is
quasiconformal off a relatively closed set `F` and agrees on `F` with a quasiconformal map is
quasiconformal, with the same derivative almost everywhere on `F`.

This file proves its analytic core, independently of any definition of quasiconformality
(`hasWeakFDerivOn_of_eq_zero_off`). Let `U ⊆ Ω` be open, and let `u` be continuous on `Ω` and
vanish on `Ω ∖ U`. Suppose `u` has weak derivative `D` on `U`, and `D`, extended by `0`, is locally
integrable on `Ω`. Then `u` is weakly differentiable on all of `Ω`, with weak derivative `D` on
`{x ∈ U | u x ≠ 0}` and `0` elsewhere. In particular `D = 0` a.e. on `{x ∈ U | u x = 0}`.

With `u = g - f` for homeomorphisms `f`, `g` that agree on `F = Ω ∖ U`, this gives
`g ∈ W^{1,1}_loc(Ω)` with `Dg = Df` a.e. on `F`, once `Dg` is locally integrable up to `F`.

**Proof.**
1. Compose with the smooth truncation `T_ε`, which vanishes on `‖y‖ ≤ ε` and is the identity for
   `‖y‖² ≥ 2ε²`. On `U` the chain rule gives the weak derivative `DT_ε(u) ∘ D`. On the open set
   `{‖u‖ < ε}`, which contains `Ω ∖ U`, both `T_ε ∘ u` and that derivative vanish. Gluing over
   the cover gives a weak derivative on `Ω`.
2. As `ε → 0`, `T_ε ∘ u → u` uniformly, and `DT_ε(u) ∘ D → 1_{u ≠ 0} D` pointwise with a dominating
   function. Weak derivatives pass to `L¹` limits on relatively compact subdomains.
-/

open MeasureTheory Filter Topology TopologicalSpace Set Metric
open scoped ENNReal NNReal

namespace Thurston

open Truncation

variable {Ω U : Set ℂ} {u : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}

/-- The truncated function has a weak derivative on all of `Ω`. -/
theorem hasWeakFDerivOn_truncate (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ContinuousOn u Ω) (hzero : ∀ x ∈ Ω, x ∉ U → u x = 0)
    (hD : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ u D) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x => T ε (u x))
      (U.indicator fun x => (fderiv ℝ (T ε) (u x)).comp (D x)) := by
  set G := U.indicator fun x => (fderiv ℝ (T ε) (u x)).comp (D x) with hG
  have h1 : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ (fun x => T ε (u x)) G := by
    refine (hD.contDiff_comp (hu.mono hUΩ) (contDiff_T ε)).congr_ae_deriv ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [hG, indicator_of_mem hx]
  set V : Set ℂ := Ω ∩ u ⁻¹' ball 0 ε with hVdef
  have hV : IsOpen V := hu.isOpen_inter_preimage hΩ isOpen_ball
  have hVsmall : ∀ x ∈ V, ‖u x‖ < ε := fun x hx => mem_ball_zero_iff.1 hx.2
  have h2 : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ (fun x => T ε (u x)) G := by
    have h0 : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ (0 : ℂ → ℂ) 0 :=
      TauCeti.hasWeakFDerivOn_zero
    refine (h0.congr_ae ?_).congr_ae_deriv ?_
    · refine (ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      change (0 : ℂ) = T ε (u x)
      rw [T_eq_zero hε (hVsmall x hx).le]
    · refine (ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      by_cases hxU : x ∈ U
      · rw [hG, indicator_of_mem hxU]
        change (0 : ℂ →L[ℝ] ℂ) = _
        rw [fderiv_T_of_lt hε (hVsmall x hx), ContinuousLinearMap.zero_comp]
      · rw [hG, indicator_of_notMem hxU]
        rfl
  have h3 := h1.sup h2
  have heq : (⟨U, hU⟩ ⊔ ⟨V, hV⟩ : Opens ℂ) = ⟨Ω, hΩ⟩ := by
    apply Opens.ext
    rw [Opens.coe_sup]
    ext x
    simp only [Opens.coe_mk, mem_union]
    constructor
    · rintro (hx | hx)
      · exact hUΩ hx
      · exact hx.1
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · refine Or.inr ⟨hx, ?_⟩
        rw [mem_preimage, hzero x hx hxU]
        exact mem_ball_self hε
  rwa [heq] at h3

/-- **The Sobolev core of Royden's glueing lemma.** If `u` is continuous on `Ω`, vanishes on
`Ω ∖ U`, and has a weak derivative `D` on `U` that is locally integrable on `Ω` when extended by
`0`, then `u` has the weak derivative `1_{x ∈ U, u x ≠ 0} D` on `Ω`. -/
theorem hasWeakFDerivOn_of_eq_zero_off (hΩ : IsOpen Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ContinuousOn u Ω) (hzero : ∀ x ∈ Ω, x ∉ U → u x = 0)
    (hD : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ u D)
    (hDint : LocallyIntegrableOn (U.indicator D) Ω volume) :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u ((U ∩ u ⁻¹' {0}ᶜ).indicator D) := by
  set S : Set ℂ := U ∩ u ⁻¹' {0}ᶜ with hSdef
  have hS : IsOpen S := (hu.mono hUΩ).isOpen_inter_preimage hU isOpen_compl_singleton
  have hSU : S ⊆ U := inter_subset_left
  have hSind : S.indicator D = S.indicator (U.indicator D) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem (hSU hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_T₁
  obtain ⟨B, hB0, hB⟩ := exists_bound_T₁_sub
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  set K := closure (W : Set ℂ)
  have hWK : (W : Set ℂ) ⊆ K := subset_closure
  have hμW : volume (W : Set ℂ) ≠ ⊤ := (measure_mono hWK).trans_lt hWc.measure_lt_top |>.ne
  have hDK : IntegrableOn (U.indicator D) K volume := hDint.integrableOn_compact_subset hWΩ hWc
  refine TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (u := fun n x => T (ε n) (u x))
    (U := fun n => U.indicator fun x => (fderiv ℝ (T (ε n)) (u x)).comp (D x)) ?_ ?_ ?_ ?_ ?_
  · exact (hu.mono (hWK.trans hWΩ)).locallyIntegrableOn W.isOpen.measurableSet
  · intro v
    have hint : IntegrableOn (S.indicator D) K volume := by
      rw [hSind]
      exact hDK.indicator hS.measurableSet
    have hint' : IntegrableOn (fun x => S.indicator D x v) K volume :=
      (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hint
    exact (hint'.mono_set hWK).locallyIntegrableOn
  · intro n
    exact (hasWeakFDerivOn_truncate hΩ hU hUΩ hu hzero hD (hε n)).mono (hWK.trans hWΩ)
  · -- uniform convergence of the truncations
    have hb : ∀ n x, ‖T (ε n) (u x) - u x‖ₑ ≤ ENNReal.ofReal (ε n * B) := fun n x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_T_sub_le (hε n) hB (u x))
    have hlim : Tendsto (fun n => ENNReal.ofReal (ε n * B) * volume (W : Set ℂ)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (ε n * B)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        simpa using hεt.mul_const B
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hμW)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    calc ∫⁻ x in (W : Set ℂ), ‖T (ε n) (u x) - u x‖ₑ
        ≤ ∫⁻ _ in (W : Set ℂ), ENNReal.ofReal (ε n * B) :=
          lintegral_mono fun x => hb n x
      _ = _ := setLIntegral_const _ _
  · -- dominated convergence of the derivatives
    set Dbar := U.indicator D with hDbar
    have hGn : ∀ n, (U.indicator fun x => (fderiv ℝ (T (ε n)) (u x)).comp (D x)) =
        fun x => (fderiv ℝ (T (ε n)) (u x)).comp (Dbar x) := by
      intro n
      funext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, hDbar, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hDbar, indicator_of_notMem hx,
          ContinuousLinearMap.comp_zero]
    have hlim : Tendsto (fun n => ∫⁻ x in (W : Set ℂ),
        ‖(fderiv ℝ (T (ε n)) (u x)).comp (Dbar x) - S.indicator D x‖ₑ) atTop
        (𝓝 (∫⁻ _ in (W : Set ℂ), 0)) := by
      have hDbarW : IntegrableOn Dbar W volume := hDK.mono_set hWK
      have hmeasD : AEStronglyMeasurable Dbar (volume.restrict W) := hDbarW.aestronglyMeasurable
      have hmeasT : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (T (ε n)) (u x))
          (volume.restrict W) := fun n =>
        (((contDiff_T (ε n) (n := 1)).continuous_fderiv one_ne_zero).comp_continuousOn
          (hu.mono (hWK.trans hWΩ))).aestronglyMeasurable W.isOpen.measurableSet
      have hmeasS : AEStronglyMeasurable (S.indicator D) (volume.restrict W) := by
        rw [hSind]
        exact hmeasD.indicator hS.measurableSet
      refine tendsto_lintegral_of_dominated_convergence'
        (fun x => ENNReal.ofReal (M + 1) * ‖Dbar x‖ₑ) (fun n => ?_) (fun n => ?_) ?_ ?_
      · exact (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.comp_aestronglyMeasurable₂
          (hmeasT n) hmeasD).sub hmeasS).eNorm
      · refine Eventually.of_forall fun x => ?_
        have hT : ‖fderiv ℝ (T (ε n)) (u x)‖ ≤ M := by
          rw [fderiv_T (hε n)]
          exact hM _
        have hSle : ‖S.indicator D x‖ ≤ ‖Dbar x‖ := by
          rw [hSind]
          exact norm_indicator_le_norm_self _ _
        have h1 : ‖(fderiv ℝ (T (ε n)) (u x)).comp (Dbar x) - S.indicator D x‖ ≤
            (M + 1) * ‖Dbar x‖ := by
          calc _ ≤ ‖(fderiv ℝ (T (ε n)) (u x)).comp (Dbar x)‖ + ‖S.indicator D x‖ :=
                norm_sub_le _ _
            _ ≤ M * ‖Dbar x‖ + ‖Dbar x‖ := by
                gcongr
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
            _ = (M + 1) * ‖Dbar x‖ := by ring
        dsimp only
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal h1
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDbarW.2.ne
      · refine Eventually.of_forall fun x => ?_
        by_cases hxU : x ∈ U
        · by_cases hux : u x = 0
          · have hxS : x ∉ S := fun h => h.2 hux
            refine tendsto_const_nhds.congr fun n => ?_
            rw [indicator_of_notMem hxS, hux,
              fderiv_T_of_lt (hε n) (by rw [norm_zero]; exact hε n),
              ContinuousLinearMap.zero_comp, sub_zero, eNorm_zero]
          · have hxS : x ∈ S := ⟨hxU, hux⟩
            have hpos : 0 < ‖u x‖ ^ 2 := by positivity
            have hev : ∀ᶠ n in atTop, 2 * ε n ^ 2 < ‖u x‖ ^ 2 := by
              have : Tendsto (fun n => 2 * ε n ^ 2) atTop (𝓝 0) := by
                simpa using (hεt.pow 2).const_mul 2
              exact this.eventually (gt_mem_nhds hpos)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with n hn
            rw [fderiv_T_of_gt (hε n) hn, ContinuousLinearMap.id_comp, indicator_of_mem hxS,
              hDbar, indicator_of_mem hxU, sub_self, eNorm_zero]
        · have hxS : x ∉ S := fun h => hxU h.1
          refine tendsto_const_nhds.congr fun n => ?_
          rw [indicator_of_notMem hxS, hDbar, indicator_of_notMem hxU,
            ContinuousLinearMap.comp_zero, sub_zero, eNorm_zero]
    rw [lintegral_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [hGn n]

end Thurston
