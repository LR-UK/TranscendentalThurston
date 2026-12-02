module

public import Thurston.Cylinder.LiftQD
public import Thurston.Teichmuller.PullbackQuadDiff
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

/-! # Pulling meromorphic quadratic coefficients back through analytic embeddings -/

open Set Function Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y]

/-- The lifted coefficient may be computed in any target chart. This
change-of-chart identity only uses compatibility of the coefficients. -/
theorem liftQD_eq_target_chart_of_isDiffFamily {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q) {G : Y → X} {x : Y} {y₀ : X}
    {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ x).symm z))
    (hy₀ : G ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y₀).source) :
    liftQD q G x z = q y₀ (chartAt ℂ y₀ (G ((chartAt ℂ x).symm z))) *
      deriv (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) z ^ 2 := by
  set p := (chartAt ℂ x).symm z with hp
  set gp := G p with hgp
  set w := chartAt ℂ gp gp with hw
  have hgps : gp ∈ (chartAt ℂ gp).source := mem_chart_source ℂ gp
  have hwt : w ∈ (chartAt ℂ gp).target := (chartAt ℂ gp).map_source hgps
  have hwy : (chartAt ℂ gp).symm w ∈ (chartAt ℂ y₀).source := by
    rw [hw, (chartAt ℂ gp).left_inv hgps]; exact hy₀
  set σ := chartTransition y₀ gp with hσ
  have hσw : σ w = chartAt ℂ y₀ gp := by
    show chartAt ℂ y₀ ((chartAt ℂ gp).symm (chartAt ℂ gp gp)) = _
    rw [(chartAt ℂ gp).left_inv hgps]
  obtain ⟨hσd, -⟩ := s23_transition y₀ gp hwt hwy
  have hlaw := hq.2 y₀ gp w hwt hwy
  simp only [zpow_ofNat, pow_zero, mul_one] at hlaw
  rw [show chartTransition y₀ gp w = chartAt ℂ y₀ gp from hσw] at hlaw
  set h : ℂ → ℂ := fun z' => chartAt ℂ gp (G ((chartAt ℂ x).symm z')) with hh
  have hps : p ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hGc : ContinuousAt (fun z' => G ((chartAt ℂ x).symm z')) z :=
    hG.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hz)
  have hev : (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) =ᶠ[𝓝 z] σ ∘ h := by
    filter_upwards [hGc.eventually ((chartAt ℂ gp).open_source.mem_nhds hgps)] with z' hz'
    show chartAt ℂ y₀ (G ((chartAt ℂ x).symm z')) =
      chartAt ℂ y₀ ((chartAt ℂ gp).symm (chartAt ℂ gp (G ((chartAt ℂ x).symm z'))))
    rw [(chartAt ℂ gp).left_inv hz']
  have hhd : DifferentiableAt ℂ h z := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ gp ∘ G ∘ (chartAt ℂ x).symm) z :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ gp) hgps).comp z
        (hG.comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz))
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hhz : h z = w := rfl
  have hderiv : deriv (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) z =
      deriv σ w * deriv h z := by
    rw [hev.deriv_eq, ← hhz]
    exact deriv_comp z (by rw [hhz]; exact hσd) hhd
  unfold liftQD
  rw [← hp, ← hgp, hderiv, hlaw]
  ring

/-- The pulled-back family is zero off the source chart target. -/
def pullbackMeromorphicQD (q : X → ℂ → ℂ) (G : Y → X) (x : Y) : ℂ → ℂ :=
  (chartAt ℂ x).target.indicator (liftQD q G x)

theorem isDiffFamily_pullbackMeromorphicQD
    (q : X → ℂ → ℂ) {G : Y → X} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) :
    IsDiffFamily 2 0 (pullbackMeromorphicQD q G) := by
  refine ⟨fun x z hz => indicator_of_notMem hz _, fun x y z hz hx => ?_⟩
  have hTr : chartTransition x y z ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hx
  simp only [pullbackMeromorphicQD, indicator_of_mem hz, indicator_of_mem hTr, zpow_ofNat,
    pow_zero, mul_one]
  exact liftQD_law hz hx (hG _)

/-- A locally injective analytic map preserves the order of the
meromorphic quadratic differential it pulls back. -/
theorem pullbackMeromorphicQD_meromorphicAt_and_order
    {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) (hGi : InjOn G V)
    {y : Y} (hy : y ∈ V)
    (hMer : MeromorphicAt (q (G y)) (chartAt ℂ (G y) (G y))) :
    MeromorphicAt (pullbackMeromorphicQD q G y) (chartAt ℂ y y) ∧
      meromorphicOrderAt (pullbackMeromorphicQD q G y) (chartAt ℂ y y) =
        meromorphicOrderAt (q (G y)) (chartAt ℂ (G y) (G y)) := by
  let c := chartAt ℂ y y
  have hGc : ContinuousOn G V := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hc : c ∈ pbDom G V y :=
    chart_mem_pbDom (mem_chart_source ℂ y) hy (mem_chart_source ℂ (G y))
  have hOpen : IsOpen (pbDom G V y) := isOpen_pbDom hV hGc y
  let a := pbLocal G y
  have ha : AnalyticAt ℂ a c :=
    ((differentiableOn_pbLocal hG y).analyticOnNhd hOpen) c hc
  have ha₀ : deriv a c ≠ 0 :=
    deriv_pbLocal_ne_zero hV hGc hG (fun _ hx => ⟨V, hV.mem_nhds hx, hGi⟩) hc
  have haEq : a c = chartAt ℂ (G y) (G y) := by
    simp only [a, pbLocal, c, Function.comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have he : pullbackMeromorphicQD q G y =ᶠ[𝓝 c] fun w => q (G y) (a w) * deriv a w ^ 2 := by
    filter_upwards [hOpen.mem_nhds hc] with w hw
    rw [pullbackMeromorphicQD, indicator_of_mem hw.1]
    exact liftQD_eq_target_chart_of_isDiffFamily hq hw.1 (hG _ hw.2.1) hw.2.2
  have hMer' : MeromorphicAt (q (G y)) (a c) := haEq.symm ▸ hMer
  have hR : MeromorphicAt ((q (G y)) ∘ a) c := hMer'.comp_analyticAt ha
  have hF : AnalyticAt ℂ (fun w => deriv a w ^ 2) c := ha.deriv.pow _
  have hF₀ : meromorphicOrderAt (fun w => deriv a w ^ 2) c = 0 :=
    (hF.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).2 (pow_ne_zero _ ha₀)
  have hEq : pullbackMeromorphicQD q G y =ᶠ[𝓝[≠] c]
      fun w => q (G y) (a w) * deriv a w ^ 2 := he.filter_mono nhdsWithin_le_nhds
  refine ⟨(hR.mul hF.meromorphicAt).congr hEq.symm, ?_⟩
  rw [meromorphicOrderAt_congr hEq]
  change meromorphicOrderAt (((q (G y)) ∘ a) * fun w => deriv a w ^ 2) c = _
  rw [meromorphicOrderAt_mul hR hF.meromorphicAt, hF₀, add_zero,
    meromorphicOrderAt_comp_of_deriv_ne_zero ha ha₀, haEq]

/-- The diagonal coefficient in a planar parametrization is the same
meromorphic pullback, with the chart on the plane suppressed. -/
theorem pbQD_diagonal_meromorphicAt_and_order
    {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    {G : ℂ → X} {V : Set ℂ} (hV : IsOpen V)
    (hG : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) (hGi : InjOn G V) {z : ℂ} (hz : z ∈ V)
    (hMer : MeromorphicAt (q (G z)) (chartAt ℂ (G z) (G z))) :
    MeromorphicAt (fun w => pbQD q G w w) z ∧
      meromorphicOrderAt (fun w => pbQD q G w w) z =
        meromorphicOrderAt (q (G z)) (chartAt ℂ (G z) (G z)) := by
  have hChart (w : ℂ) : chartAt ℂ w = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  have hEq : pullbackMeromorphicQD q G z = fun w => pbQD q G w w := by
    funext w
    simp [pullbackMeromorphicQD, liftQD, pbQD, pbLocal, Function.comp_def]
  simpa only [hEq, hChart, OpenPartialHomeomorph.refl_apply, id_eq] using
    pullbackMeromorphicQD_meromorphicAt_and_order hq hV hG hGi hz hMer

/-- The diagonal proof uses the preferred target coordinate at the point. -/
theorem pbQD_diagonal_formula {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (q : Z → ℂ → ℂ) (b : ℂ → Z) (z : ℂ) :
    pbQD q b z z = q (b z) (chartAt ℂ (b z) (b z)) *
      deriv (fun w => chartAt ℂ (b z) (b w)) z ^ 2 := by
  have h : chartAt ℂ z = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  unfold pbQD pbLocal
  rw [h]
  rfl

/-- The diagonal of a pulled-back quadratic family agrees with the
diagonal of the composite pullback. -/
theorem pbQD_diagonal_pullbackMeromorphicQD
    (q : X → ℂ → ℂ) {G : Y → X} {b : ℂ → Y} {z : ℂ}
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) :
    pbQD (pullbackMeromorphicQD q G) b z z = pbQD q (G ∘ b) z z := by
  let y := b z
  let a := G y
  let B (w : ℂ) := chartAt ℂ y (b w)
  let T (w : ℂ) := chartAt ℂ a (G ((chartAt ℂ y).symm w))
  let L (w : ℂ) := chartAt ℂ a (G (b w))
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hU : B z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hInv : (chartAt ℂ y).symm (B z) = y := (chartAt ℂ y).left_inv hy
  have hBd : DifferentiableAt ℂ B z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hy).comp z hb)
  have hTd : DifferentiableAt ℂ T (B z) := by
    apply mdifferentiableAt_iff_differentiableAt.1
    have hInvD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ y).symm (B z) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hU
    have hG' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm (B z)) := hInv.symm ▸ hG
    have hAt : G ((chartAt ℂ y).symm (B z)) ∈ (chartAt ℂ a).source := by
      rw [hInv]
      exact mem_chart_source ℂ a
    exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hAt).comp (B z) (hG'.comp _ hInvD)
  have hEq : T ∘ B =ᶠ[𝓝 z] L := by
    filter_upwards [hb.continuousAt.eventually ((chartAt ℂ y).open_source.mem_nhds hy)] with u hu
    change chartAt ℂ a (G ((chartAt ℂ y).symm (chartAt ℂ y (b u)))) = _
    rw [(chartAt ℂ y).left_inv hu]
  have hDer : deriv L z = deriv T (B z) * deriv B z :=
    ((hTd.hasDerivAt.comp z hBd.hasDerivAt).congr_of_eventuallyEq hEq.symm).deriv
  rw [pbQD_diagonal_formula, pbQD_diagonal_formula]
  change pullbackMeromorphicQD q G y (B z) * deriv B z ^ 2 =
    q a (chartAt ℂ a a) * deriv L z ^ 2
  rw [pullbackMeromorphicQD, indicator_of_mem hU]
  have hRaw : liftQD q G y (B z) = q a (chartAt ℂ a a) * deriv T (B z) ^ 2 := by
    unfold liftQD
    rw [hInv]
  rw [hRaw, hDer, mul_pow, mul_assoc]

/-- The analytic change of planar parameter contributes its squared
derivative to the diagonal coefficient. -/
theorem pbQD_diagonal_comp_complex_meromorphic
    (q : X → ℂ → ℂ) {b : ℂ → X} {τ : ℂ → ℂ} {z : ℂ}
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b (τ z)) (hτ : DifferentiableAt ℂ τ z) :
    pbQD q (b ∘ τ) z z = pbQD q b (τ z) (τ z) * deriv τ z ^ 2 := by
  let a := b (τ z)
  let B (w : ℂ) := chartAt ℂ a (b w)
  have hB : DifferentiableAt ℂ B (τ z) := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) (mem_chart_source ℂ a)).comp _ hb)
  have hDer : deriv (B ∘ τ) z = deriv B (τ z) * deriv τ z := deriv_comp z hB hτ
  rw [pbQD_diagonal_formula, pbQD_diagonal_formula]
  change q a (chartAt ℂ a a) * deriv (B ∘ τ) z ^ 2 =
    (q a (chartAt ℂ a a) * deriv B (τ z) ^ 2) * deriv τ z ^ 2
  rw [hDer, mul_pow, mul_assoc]

end Thurston
