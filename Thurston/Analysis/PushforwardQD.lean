module

public import Thurston.Analysis.BranchAreaOnCover

@[expose] public section

/-! # The quadratic pushforward as a sum over actual distinct fibres -/

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The derivative in a fixed target chart changes by the holomorphic
transition derivative when the target chart is replaced. -/
theorem deriv_pairExpr_change_target {G : Y → X} {y : Y} (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (a b : X) (ha : G y ∈ (chartAt ℂ a).source) (hb : G y ∈ (chartAt ℂ b).source) :
    deriv (MS.pairExpr G y b) (chartAt ℂ y y) =
      deriv (chartTransition b a) (chartAt ℂ a (G y)) *
        deriv (MS.pairExpr G y a) (chartAt ℂ y y) := by
  let z := chartAt ℂ y y
  let g := MS.pairExpr G y a
  let τ := chartTransition b a
  let p := fun w => G ((chartAt ℂ y).symm w)
  have hy := mem_chart_source ℂ y
  have hz := (chartAt ℂ y).map_source hy
  have hzy : (chartAt ℂ y).symm z = y := (chartAt ℂ y).left_inv hy
  have hp : ContinuousAt p z :=
    (hzy.symm ▸ hG.continuousAt).comp ((chartAt ℂ y).continuousAt_symm hz)
  have hpz : p z = G y := congrArg G hzy
  have hev : MS.pairExpr G y b =ᶠ[𝓝 z] τ ∘ g := by
    filter_upwards [hp.eventually ((chartAt ℂ a).open_source.mem_nhds (hpz.symm ▸ ha))] with w hw
    change chartAt ℂ b (p w) = chartAt ℂ b ((chartAt ℂ a).symm (chartAt ℂ a (p w)))
    rw [(chartAt ℂ a).left_inv hw]
  have haz : (G ∘ (chartAt ℂ y).symm) z ∈ (chartAt ℂ a).source := by
    change p z ∈ (chartAt ℂ a).source
    rwa [hpz]
  have hg : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) haz).comp z
      (((hzy.symm ▸ hG) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm z)).comp z
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hz)))
  have hτ : DifferentiableAt ℂ τ (chartAt ℂ a (G y)) := s23_transition_differentiableAt b a
    ((chartAt ℂ a).map_source ha) (by rwa [(chartAt ℂ a).left_inv ha])
  have hgz : g z = chartAt ℂ a (G y) := congrArg (chartAt ℂ a) hpz
  rw [hev.deriv_eq, ← hgz]
  exact deriv_comp z (hgz.symm ▸ hτ) hg

/-- The contribution of one inverse germ is the source coefficient divided by
the square of the forward derivative in the selected target chart. -/
def pushforwardQDTerm (q : Y → ℂ → ℂ) (G : Y → X) (a : X) (y : Y) : ℂ :=
  q y (chartAt ℂ y y) / deriv (MS.pairExpr G y a) (chartAt ℂ y y) ^ 2

/-- Pushforward through the open covering domain, as a sum over its distinct
inverse images. The coefficients are zero off their chart domains. -/
def pushforwardQD (q : Y → ℂ → ℂ) (G : Y → X) (V : Set Y) (a : X) (z : ℂ) : ℂ :=
  (chartAt ℂ a).target.indicator
    (fun w => ∑' y : (fun y : V => G y) ⁻¹' {(chartAt ℂ a).symm w}, pushforwardQDTerm q G a y.1) z

/-- The quadratic pushforward only depends on the map on the open
covering domain. Its derivative at every contributing point is local. -/
theorem pushforwardQD_congr_on (q : Y → ℂ → ℂ) {G H : Y → X} {V : Set Y}
    (hV : IsOpen V) (h : EqOn G H V) :
    pushforwardQD q G V = pushforwardQD q H V := by
  funext a z
  unfold pushforwardQD
  by_cases hz : z ∈ (chartAt ℂ a).target
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    let x := (chartAt ℂ a).symm z
    let I := (fun y : V => G y) ⁻¹' {x}
    let J := (fun y : V => H y) ⁻¹' {x}
    have heq : I = J := by
      ext y
      change (G (y : Y) = x) ↔ (H (y : Y) = x)
      rw [h y.2]
    change (∑' y : I, pushforwardQDTerm q G a y.1) =
      ∑' y : J, pushforwardQDTerm q H a y.1
    rw [← heq]
    refine tsum_congr fun y => ?_
    have hmem : ∀ᶠ u in 𝓝 ((y.1 : V) : Y), u ∈ V := hV.mem_nhds y.1.2
    have hnear : G =ᶠ[𝓝 ((y.1 : V) : Y)] H := hmem.mono fun _ hy => h hy
    let w : Y := y.1
    have hw := mem_chart_source ℂ w
    have hsym : ContinuousAt (chartAt ℂ w).symm (chartAt ℂ w w) :=
      (chartAt ℂ w).continuousAt_symm ((chartAt ℂ w).map_source hw)
    have hsym' : Tendsto (chartAt ℂ w).symm (𝓝 (chartAt ℂ w w)) (𝓝 w) := by
      have ht := hsym.tendsto
      rwa [(chartAt ℂ w).left_inv hw] at ht
    have hpair : MS.pairExpr G w a =ᶠ[𝓝 (chartAt ℂ w w)] MS.pairExpr H w a :=
      (hnear.comp_tendsto hsym').fun_comp (chartAt ℂ a)
    unfold pushforwardQDTerm
    rw [hpair.deriv_eq]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
/-- The fibre formula has the precise quadratic chart law. -/
theorem isDiffFamily_pushforwardQD (q : Y → ℂ → ℂ) {G : Y → X} {V : Set Y}
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    IsDiffFamily 2 0 (pushforwardQD q G V) := by
  refine ⟨fun a z hz => indicator_of_notMem hz _, ?_⟩
  intro b a z hz hab
  let τ := chartTransition b a
  let w := (chartAt ℂ a).symm z
  have hta : w ∈ (chartAt ℂ a).source := (chartAt ℂ a).map_target hz
  have hbz : τ z ∈ (chartAt ℂ b).target := (chartAt ℂ b).map_source hab
  have heq : (chartAt ℂ b).symm (τ z) = w := (chartAt ℂ b).left_inv hab
  have hz' : chartAt ℂ a w = z := (chartAt ℂ a).right_inv hz
  have hτn := (s23_transition b a hz hab).2
  change pushforwardQD q G V a z = pushforwardQD q G V b (τ z) *
    deriv τ z ^ (2 : ℤ) * conj (deriv τ z) ^ (0 : ℤ)
  have h₂ : (chartAt ℂ b).symm (τ z) = (chartAt ℂ a).symm z := heq
  simp only [zpow_ofNat, pow_zero, mul_one]
  unfold pushforwardQD
  rw [indicator_of_mem hz, indicator_of_mem hbz, h₂]
  let F := (fun y : V => G y) ⁻¹' {w}
  change (∑' y : F, pushforwardQDTerm q G a y.1) =
    (∑' y : F, pushforwardQDTerm q G b y.1) * (deriv τ z) ^ (2 : ℕ)
  rw [← tsum_mul_right]
  refine tsum_congr fun (y : F) => ?_
  have hy : G (y.1 : Y) = w := y.2
  have hd := deriv_pairExpr_change_target (hG _ y.1.2) a b (hy.symm ▸ hta) (hy.symm ▸ hab)
  rw [hy, hz'] at hd
  simp only [pushforwardQDTerm, hd, mul_pow, div_mul_eq_mul_div]
  by_cases hc : deriv (MS.pairExpr G (y.1 : Y) a) (chartAt ℂ (y.1 : Y) (y.1 : Y)) = 0
  · simp [hc]
  · field_simp [hc, hτn]
    rfl

end Thurston
