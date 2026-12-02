module

public import Thurston.Obstruction.UnramifiedPullbackPole
public import Thurston.Teichmuller.PullbackQuadDiff
public import Thurston.Teichmuller.RestrictQD

@[expose] public section

/-! # A simple pole obstructs proportionality on a punctured neighbourhood -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {OX : TopologicalSpace.Opens X} {OY : TopologicalSpace.Opens Y}

/-- The local expression on the open subsurfaces agrees with the local
expression on the ambient surfaces whenever the maps agree near the base point. -/
theorem pbLocal_opens_eventuallyEq {F : Y → X} {G : OY → OX} {V : Set OY}
    (hV : IsOpen V) (hF : ∀ x ∈ V, (G x : X) = F x) {p : OY} (hp : p ∈ V) :
    pbLocal G p =ᶠ[𝓝 (chartAt ℂ p p)] pbLocal F (p : Y) := by
  have hU := (chartAt ℂ p).isOpen_inter_preimage_symm hV
  have hpU : chartAt ℂ p p ∈
      (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' V := by
    refine ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), ?_⟩
    simpa only [mem_preimage, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] using hp
  filter_upwards [hU.mem_nhds hpU] with z hz
  have hG := hF ((chartAt ℂ p).symm z) hz.2
  simp only [pbLocal, Function.comp_apply, chart_subtype_apply]
  rw [hG, hF p hp, chart_subtype_symm_val p hz.1]

/-- A pointwise proportionality on the open surfaces is impossible at
an unramified preimage of a simple pole when that preimage lies in the
unpunctured source. -/
theorem false_of_proportional_near_unramified_pole
    {F : Y → X} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {p : OY} (hInj : ∃ N ∈ 𝓝 (p : Y), InjOn F N)
    {G : OY → OX} {V : Set OY} (hV : IsOpen V)
    (hG : ∀ x ∈ V, (G x : X) = F x) (hpV : ∀ᶠ x in 𝓝[≠] p, x ∈ V)
    {Q : X → ℂ → ℂ} (hQ : IsDiffFamily 2 0 Q)
    (hPole : meromorphicOrderAt (Q (F p)) (chartAt ℂ (F p) (F p)) = ((-1 : ℤ) : WithTop ℤ))
    {q : OX → ℂ → ℂ}
    (hcoeff : ∀ x : OX, q x (chartAt ℂ x x) = Q x (chartAt ℂ (x : X) (x : X)))
    {r : OY → ℂ → ℂ} (hr : IsHolQuadDiff r) {b : ℂ} (hb : b ≠ 0)
    (hEq : ∀ x ∈ V, r x (chartAt ℂ x x) = b * pbQD q G x (chartAt ℂ x x)) : False := by
  let y : Y := p
  let g := pbLocal F y
  let z₀ := chartAt ℂ p p
  have hz₀ : z₀ = chartAt ℂ y y := rfl
  have hyU := chart_mem_pbDom (G := F) (V := univ) (mem_chart_source ℂ y)
    (mem_univ y) (mem_chart_source ℂ (F y))
  have hg : AnalyticAt ℂ g z₀ := by
    rw [hz₀]
    have hOpen := isOpen_pbDom (G := F) (V := univ) isOpen_univ hF.continuous.continuousOn y
    exact (differentiableOn_pbLocal (fun x _ => hF x) y).analyticOnNhd hOpen _ hyU
  obtain ⟨N, hN, hNI⟩ := hInj
  obtain ⟨U, hUN, hU, hy⟩ := mem_nhds_iff.mp hN
  have hUloc := chart_mem_pbDom (G := F) (V := U) (mem_chart_source ℂ y) hy
    (mem_chart_source ℂ (F y))
  have hgd : deriv g z₀ ≠ 0 :=
    deriv_pbLocal_ne_zero hU hF.continuous.continuousOn (fun x _ => hF x)
      (fun x hx => ⟨U, hU.mem_nhds hx, hNI.mono hUN⟩) hUloc
  have hgz : g z₀ = chartAt ℂ (F y) (F y) := by
    simp only [g, pbLocal, Function.comp_apply, hz₀, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have hPole' : meromorphicOrderAt (Q (F y)) (g z₀) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [hgz]
    exact hPole
  have hpT : z₀ ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hpZ : (chartAt ℂ p).symm z₀ = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hVnear : ∀ᶠ z in 𝓝[≠] z₀, (chartAt ℂ p).symm z ∈ V := by
    have hcont : Tendsto (chartAt ℂ p).symm (𝓝 z₀) (𝓝 p) :=
      by simpa only [hpZ] using ((chartAt ℂ p).continuousAt_symm hpT).tendsto
    have hne : ∀ᶠ z in 𝓝[≠] z₀, (chartAt ℂ p).symm z ≠ p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_target.mem_nhds hpT),
        self_mem_nhdsWithin] with z hz hne he
      apply hne
      exact (chartAt ℂ p).symm.injOn hz hpT (he.trans hpZ.symm)
    have ht : Tendsto (chartAt ℂ p).symm (𝓝[≠] z₀) (𝓝[≠] p) :=
      tendsto_inf.2 ⟨hcont.mono_left nhdsWithin_le_nhds, tendsto_principal.2 hne⟩
    exact ht.eventually hpV
  have hAmbNear : ∀ᶠ z in 𝓝[≠] z₀, z ∈ pbDom F univ y :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_pbDom isOpen_univ hF.continuous.continuousOn y).mem_nhds hyU)
  have he : r p =ᶠ[𝓝[≠] z₀] fun z => b * (Q (F y) (g z) * deriv g z ^ 2) := by
    filter_upwards [hVnear, hAmbNear,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_target.mem_nhds hpT)] with z hzV hzU hzT
    let x : OY := (chartAt ℂ p).symm z
    have hxV : x ∈ V := hzV
    have hxval : (x : Y) = (chartAt ℂ y).symm z := chart_subtype_symm_val p hzT
    let w := chartAt ℂ x x
    have hw : w = chartTransition x p z := rfl
    have hw' : w = chartTransition (x : Y) y z := by
      change chartAt ℂ x x = chartAt ℂ (x : Y) ((chartAt ℂ y).symm z)
      rw [← hxval, chart_subtype_apply]
    have hd : deriv (chartTransition x p) z = deriv (chartTransition (x : Y) y) z := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [(chartAt ℂ p).open_target.mem_nhds hzT] with v hv
      change chartAt ℂ x ((chartAt ℂ p).symm v) = chartAt ℂ (x : Y) ((chartAt ℂ y).symm v)
      rw [chart_subtype_apply, chart_subtype_symm_val p hv]
    have hrz := s26u_law hr p x hzT (mem_chart_source ℂ x)
    rw [← hw, hd, hEq x hxV] at hrz
    have hdiag : pbQD q G x w = pbQD Q F (x : Y) w := by
      have hgerm := pbLocal_opens_eventuallyEq hV hG hxV
      have hgval : pbLocal G x w = chartAt ℂ (G x) (G x) := by
        simp only [w, pbLocal, Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      have hfval : pbLocal F (x : Y) w = chartAt ℂ (F x) (F x) := by
        change pbLocal F (x : Y) (chartAt ℂ (x : Y) (x : Y)) = _
        simp only [pbLocal, Function.comp_apply, (chartAt ℂ (x : Y)).left_inv (mem_chart_source ℂ (x : Y))]
      rw [pbQD, pbQD, hgval, hfval, hgerm.deriv_eq, hcoeff, hG x hxV]
    have hCov := pbQD_law_of_isDiffFamily hQ isOpen_univ hF.continuous.continuousOn
      (fun x _ => hF x) (p := (x : Y)) (p' := y) hzU
      (by rw [← hxval]; exact mem_chart_source ℂ (x : Y))
      (by rw [← hxval]; exact mem_chart_source ℂ (F x))
    rw [← hw'] at hCov
    rw [hrz, hdiag, mul_assoc, ← hCov]
    rfl
  have hr0 : AnalyticAt ℂ (r p) z₀ :=
    (hr.2 p).analyticOnNhd (chartAt ℂ p).open_target _ hpT
  exact not_analyticAt_of_quadratic_pullback_unramified hg hgd hPole' hb he hr0

end Thurston
