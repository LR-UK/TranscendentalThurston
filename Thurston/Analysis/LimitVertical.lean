module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Limits of curves with vanishing horizontal variation are vertical (step L6(d))

Let `ζ` be a coordinate (for example a natural coordinate of `q`) continuous on an open region `R`.
If curves `γ_n → γ` have horizontal variation `|Re ζ(γ_n t) - Re ζ(γ_n s)| ≤ δ_n → 0` on every
parameter interval they map into `R`, then `Re ζ ∘ γ` is constant on every parameter interval that
`γ` maps into `R`: the limit follows vertical leaves there.

The bound `δ_n` comes from the horizontal penalty `‖D‖ |c| ≥ |n| e^{2t} |Re τ|`
(`horizontal_penalty`) and the `ε ds₀` component of the density: `δ_n ≤ e^{-2t_n}/(ε c)` times the
length.

* `re_eq_of_tendsto_horizontal`.
-/

open Set Filter Topology

namespace Thurston

/-- **Limits of curves with vanishing horizontal variation are vertical.** -/
theorem re_eq_of_tendsto_horizontal {K X : Type*} [TopologicalSpace K] [LinearOrder K]
    [OrderTopology K] [CompactIccSpace K] [TopologicalSpace X] {ζ : X → ℂ} {R : Set X}
    (hR : IsOpen R) (hζ : ContinuousOn ζ R) {γs : ℕ → C(K, X)} {γ : C(K, X)}
    (hlim : Tendsto γs atTop (𝓝 γ)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n (s t : K), s ≤ t → MapsTo (γs n) (Icc s t) R →
      |(ζ (γs n t)).re - (ζ (γs n s)).re| ≤ δ n)
    {s t : K} (hst : s ≤ t) (hsub : MapsTo γ (Icc s t) R) :
    (ζ (γ t)).re = (ζ (γ s)).re := by
  -- eventually the approximating curves also map `[s, t]` into `R`
  have hev : ∀ᶠ n in atTop, MapsTo (γs n) (Icc s t) R :=
    hlim.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hR).mem_nhds hsub)
  have hts : γ t ∈ R := hsub ⟨hst, le_rfl⟩
  have hss : γ s ∈ R := hsub ⟨le_rfl, hst⟩
  have hct : Tendsto (fun n => ζ (γs n t)) atTop (𝓝 (ζ (γ t))) :=
    ((hζ.continuousAt (hR.mem_nhds hts)).tendsto).comp
      ((continuous_eval_const t).tendsto γ |>.comp hlim)
  have hcs : Tendsto (fun n => ζ (γs n s)) atTop (𝓝 (ζ (γ s))) :=
    ((hζ.continuousAt (hR.mem_nhds hss)).tendsto).comp
      ((continuous_eval_const s).tendsto γ |>.comp hlim)
  have hdiff : Tendsto (fun n => |(ζ (γs n t)).re - (ζ (γs n s)).re|) atTop
      (𝓝 |(ζ (γ t)).re - (ζ (γ s)).re|) :=
    ((Complex.continuous_re.tendsto _).comp hct |>.sub
      ((Complex.continuous_re.tendsto _).comp hcs)).abs
  have hle : |(ζ (γ t)).re - (ζ (γ s)).re| ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff hδ (hev.mono fun n hn => hbound n s t hst hn)
  have := abs_nonpos_iff.1 hle
  linarith

end Thurston
