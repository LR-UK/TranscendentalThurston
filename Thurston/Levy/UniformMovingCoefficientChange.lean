module

public import Thurston.Levy.ChartLimitsCovariance
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-! # Locally uniform convergence under moving conformal coordinates -/

open Set Filter Function Metric Topology
noncomputable section
namespace Thurston

/-- Uniform convergence on a common compact coordinate set controls
composition with moving maps into that set. -/
theorem tendstoLocallyUniformlyOn_comp_moving_into_compact
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    {F τn : ℕ → ℂ → ℂ} {f τ : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop U) (hf : ContinuousOn f U)
    (hτ : TendstoLocallyUniformlyOn τn τ atTop V)
    (hMaps : MapsTo τ V K) (hMaps' : ∀ᶠ n in atTop, MapsTo (τn n) V K) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ τn n) (f ∘ τ) atTop V := by
  have hfuc := hK.uniformContinuousOn_of_continuous (hf.mono hKU)
  have hComp := hfuc.comp_tendstoLocallyUniformlyOn hτ hMaps hMaps'
  have hUnif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF K hKU hK
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).2
  intro L hLV hL
  have hL' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hComp L hLV hL
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUnif (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.1 hL' (ε / 2) (half_pos hε), hMaps'] with n h1 h2 h3 z hz
  have ha := h1 (τn n z) (h3 (hLV hz))
  have hb : dist (f (τ z)) (f (τn n z)) < ε / 2 := h2 z hz
  change dist (f (τ z)) (F n (τn n z)) < ε
  exact (dist_triangle _ (f (τn n z)) _).trans_lt (by linarith)

/-- The locally uniform limit on a cap collar is preserved by the
moving quadratic change of coordinates. -/
theorem tendstoLocallyUniformlyOn_quadratic_change
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    {F H τn : ℕ → ℂ → ℂ} {f τ : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop U) (hf : ContinuousOn f U)
    (hτ : TendstoLocallyUniformlyOn τn τ atTop V)
    (hτhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) V)
    (hMaps : MapsTo τ V K) (hMaps' : ∀ᶠ n in atTop, MapsTo (τn n) V K)
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ V, H n z = F n (τn n z) * deriv (τn n) z ^ 2) :
    TendstoLocallyUniformlyOn H (fun z => f (τ z) * deriv τ z ^ 2) atTop V := by
  have hComp := tendstoLocallyUniformlyOn_comp_moving_into_compact hU hV hK hKU hF hf hτ hMaps hMaps'
  have hDer := hτ.deriv hτhol hV
  have hAn := (hτ.differentiableOn hτhol hV).analyticOnNhd hV
  have hC := hf.comp hAn.continuousOn (hMaps.mono subset_rfl hKU)
  have hD := hAn.deriv.continuousOn
  have hProd := hComp.mul₀ (hDer.mul₀ hDer hD hD) hC (hD.mul hD)
  have hR : TendstoLocallyUniformlyOn
      (fun n z => F n (τn n z) * deriv (τn n) z ^ 2)
      (fun z => f (τ z) * deriv τ z ^ 2) atTop V := by
    convert hProd using 1
    · funext n z
      simp only [Pi.mul_apply, Function.comp_apply, pow_two]
    · funext z
      simp only [Pi.mul_apply, Function.comp_apply, pow_two]
  apply hR.congr_inseparable
  filter_upwards [hEq] with n hn z hz
  exact Inseparable.of_eq (hn z hz).symm

end Thurston
