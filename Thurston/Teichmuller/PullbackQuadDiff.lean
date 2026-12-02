module

public import Thurston.Analysis.PhaseIdentity
public import Thurston.Teichmuller.PullbackExists
public import LiZhongQC.Ch07.S26_TeichmullerUniqueness

@[expose] public section

/-! # Pulled-back quadratic differentials and the constant ratio (strict decrease, SD3)

Let `G : Y → X` be a map between Riemann surfaces that is holomorphic on an open set `V ⊆ Y`.
Let `q` be a holomorphic quadratic differential on `X`, in Li–Zhong's chart-family form.

* `pbLocal G p = φ_{G p} ∘ G ∘ φ_p⁻¹` is the local expression of `G` at `p`.
* `pbQD q G p z = q_{G p}(pbLocal G p z) · (pbLocal G p)'(z)²` is the coefficient of `G^* q` in the
  chart at `p`. It is defined on `pbDom G V p`.
* `pbQD_law`: `G^* q` obeys the transformation law of a quadratic differential.
* `exists_const_of_phase` (SD3): let `V` be connected and `G` locally injective on `V`, with
  `q ≠ 0` on connected `X`. Let `r` be a holomorphic quadratic differential on `Y` with the same
  phase as `G^* q` almost everywhere near every point of `V`. Then `r = c · G^* q` on `V` for one
  constant `c > 0`.
  - **Proof.** Fix `c`. The set of points where `r = c · G^* q` near the point (in its own chart)
    is open, by the transformation laws. It is relatively closed in `V`, by the identity theorem
    in a chart. It is nonempty for some `c` at a point `p` where `G^* q` does not vanish. There
    SD1 applies on a small disc (`exists_pos_const_of_ae_phase_eq`). Such a `p` exists because
    the zeros of `q` are isolated and `G` is locally injective.
-/

universe u v

open Set Filter Function Complex MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

section Defs

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The local expression of `G` at `p`. -/
def pbLocal (G : Y → X) (p : Y) : ℂ → ℂ := chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ p).symm

/-- The coefficient of `G^* q` in the chart at `p`. -/
def pbQD (q : X → ℂ → ℂ) (G : Y → X) (p : Y) (z : ℂ) : ℂ :=
  q (G p) (pbLocal G p z) * deriv (pbLocal G p) z ^ 2

/-- The domain of `pbLocal G p` inside `V`. -/
def pbDom (G : Y → X) (V : Set Y) (p : Y) : Set ℂ :=
  (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (V ∩ G ⁻¹' (chartAt ℂ (G p)).source)

theorem isOpen_pbDom {G : Y → X} {V : Set Y} (hV : IsOpen V) (hG : ContinuousOn G V) (p : Y) :
    IsOpen (pbDom G V p) :=
  (chartAt ℂ p).isOpen_inter_preimage_symm
    (hG.isOpen_inter_preimage hV (chartAt ℂ (G p)).open_source)

theorem mem_pbDom_iff {G : Y → X} {V : Set Y} {p : Y} {z : ℂ} :
    z ∈ pbDom G V p ↔ z ∈ (chartAt ℂ p).target ∧ (chartAt ℂ p).symm z ∈ V ∧
      G ((chartAt ℂ p).symm z) ∈ (chartAt ℂ (G p)).source := Iff.rfl

theorem chart_mem_pbDom {G : Y → X} {V : Set Y} {p x : Y} (hx : x ∈ (chartAt ℂ p).source)
    (hxV : x ∈ V) (hGx : G x ∈ (chartAt ℂ (G p)).source) : chartAt ℂ p x ∈ pbDom G V p := by
  refine ⟨(chartAt ℂ p).map_source hx, ?_⟩
  rw [mem_preimage, (chartAt ℂ p).left_inv hx]
  exact ⟨hxV, hGx⟩

theorem pbLocal_mapsTo {G : Y → X} {V : Set Y} {p : Y} {z : ℂ} (hz : z ∈ pbDom G V p) :
    pbLocal G p z ∈ (chartAt ℂ (G p)).target :=
  (chartAt ℂ (G p)).map_source hz.2.2

end Defs

section Manifold

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

theorem differentiableOn_pbLocal {G : Y → X} {V : Set Y}
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) (p : Y) :
    DifferentiableOn ℂ (pbLocal G p) (pbDom G V p) := by
  intro z hz
  obtain ⟨hzt, hzV, hzG⟩ := mem_pbDom_iff.1 hz
  have hx : (chartAt ℂ p).symm z ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hzt
  have h := ((mdifferentiableAt_iff_chart hx hzG).1 (hGd _ hzV)).2
  rw [(chartAt ℂ p).right_inv hzt] at h
  exact h.differentiableWithinAt

theorem differentiableOn_pbQD {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {V : Set Y}
    (hV : IsOpen V) (hGc : ContinuousOn G V) (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (p : Y) : DifferentiableOn ℂ (pbQD q G p) (pbDom G V p) := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  have hO := isOpen_pbDom hV hGc p
  have hd := differentiableOn_pbLocal hGd p
  refine DifferentiableOn.mul ?_ ((hd.deriv hO).pow 2)
  exact (hq'.2 (G p)).comp hd fun z hz => pbLocal_mapsTo hz

/-- `pbLocal G p'` is `σ ∘ pbLocal G p ∘ τ` near a point of the overlap. -/
theorem pbLocal_eventuallyEq {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    {p p' : Y} {z : ℂ} (hz : z ∈ pbDom G V p')
    (hzp : (chartAt ℂ p').symm z ∈ (chartAt ℂ p).source)
    (hzG : G ((chartAt ℂ p').symm z) ∈ (chartAt ℂ (G p)).source) :
    pbLocal G p' =ᶠ[𝓝 z]
      chartTransition (G p') (G p) ∘ pbLocal G p ∘ chartTransition p p' := by
  have hO : IsOpen ((chartAt ℂ p).source ∩ (V ∩ G ⁻¹' (chartAt ℂ (G p)).source)) :=
    (chartAt ℂ p).open_source.inter
      (hGc.isOpen_inter_preimage hV (chartAt ℂ (G p)).open_source)
  have hN : (chartAt ℂ p').target ∩ (chartAt ℂ p').symm ⁻¹'
      ((chartAt ℂ p).source ∩ (V ∩ G ⁻¹' (chartAt ℂ (G p)).source)) ∈ 𝓝 z :=
    ((chartAt ℂ p').isOpen_inter_preimage_symm hO).mem_nhds ⟨hz.1, hzp, hz.2.1, hzG⟩
  filter_upwards [hN] with w hw
  obtain ⟨-, hwp, -, hwG⟩ := hw
  simp only [pbLocal, chartTransition, Function.comp_apply]
  rw [(chartAt ℂ p).left_inv hwp, (chartAt ℂ (G p)).left_inv hwG]

/-- **The transformation law of `G^* q`.** -/
theorem pbQD_law_of_isDiffFamily {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hGc : ContinuousOn G V) (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {p p' : Y}
    {z : ℂ} (hz : z ∈ pbDom G V p') (hzp : (chartAt ℂ p').symm z ∈ (chartAt ℂ p).source)
    (hzG : G ((chartAt ℂ p').symm z) ∈ (chartAt ℂ (G p)).source) :
    pbQD q G p' z = pbQD q G p (chartTransition p p' z) * deriv (chartTransition p p') z ^ 2 := by
  set τ := chartTransition p p' with hτ
  set σ := chartTransition (G p') (G p) with hσ
  set x := (chartAt ℂ p').symm z with hx
  have hτz : τ z = chartAt ℂ p x := rfl
  have hτmem : τ z ∈ pbDom G V p := by
    rw [hτz]; exact chart_mem_pbDom hzp hz.2.1 hzG
  set u := pbLocal G p (τ z) with hu
  have hux : u = chartAt ℂ (G p) (G x) := by
    simp only [hu, pbLocal, Function.comp_apply, hτz, (chartAt ℂ p).left_inv hzp]
  have hut : u ∈ (chartAt ℂ (G p)).target := pbLocal_mapsTo hτmem
  have hus : (chartAt ℂ (G p)).symm u ∈ (chartAt ℂ (G p')).source := by
    rw [hux, (chartAt ℂ (G p)).left_inv hzG]; exact hz.2.2
  -- derivatives
  have hdτ : DifferentiableAt ℂ τ z :=
    s23_transition_differentiableAt p p' hz.1 hzp
  have hdg : DifferentiableAt ℂ (pbLocal G p) (τ z) :=
    (differentiableOn_pbLocal hGd p).differentiableAt
      ((isOpen_pbDom hV hGc p).mem_nhds hτmem)
  have hdσ : DifferentiableAt ℂ σ u := s23_transition_differentiableAt (G p') (G p) hut hus
  have hderiv : deriv (pbLocal G p') z = deriv σ u * (deriv (pbLocal G p) (τ z) * deriv τ z) := by
    rw [(pbLocal_eventuallyEq hV hGc hz hzp hzG).deriv_eq]
    have h1 : HasDerivAt (pbLocal G p ∘ τ) (deriv (pbLocal G p) (τ z) * deriv τ z) z :=
      hdg.hasDerivAt.comp z hdτ.hasDerivAt
    have h2 : HasDerivAt (σ ∘ (pbLocal G p ∘ τ)) (deriv σ u * (deriv (pbLocal G p) (τ z) *
        deriv τ z)) z := hdσ.hasDerivAt.comp z h1
    exact h2.deriv
  have hval : pbLocal G p' z = σ u :=
    (pbLocal_eventuallyEq hV hGc hz hzp hzG).self_of_nhds
  have hlaw : q (G p) u = q (G p') (σ u) * deriv σ u ^ 2 := by
    simpa only [zpow_ofNat, pow_zero, mul_one] using hq.2 (G p') (G p) u hut hus
  simp only [pbQD]
  rw [hderiv, hval, hlaw]
  ring

/-- Chart covariance for the pullback of a holomorphic quadratic differential. -/
theorem pbQD_law {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hGc : ContinuousOn G V) (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {p p' : Y}
    {z : ℂ} (hz : z ∈ pbDom G V p') (hzp : (chartAt ℂ p').symm z ∈ (chartAt ℂ p).source)
    (hzG : G ((chartAt ℂ p').symm z) ∈ (chartAt ℂ (G p)).source) :
    pbQD q G p' z = pbQD q G p (chartTransition p p' z) * deriv (chartTransition p p') z ^ 2 :=
  pbQD_law_of_isDiffFamily hq.1 hV hGc hGd hz hzp hzG

/-- Where `G` is locally injective, the local expression has nonzero derivative. -/
theorem deriv_pbLocal_ne_zero {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) (hGi : ∀ p ∈ V, ∃ N ∈ 𝓝 p, InjOn G N)
    {p : Y} {z : ℂ} (hz : z ∈ pbDom G V p) : deriv (pbLocal G p) z ≠ 0 := by
  obtain ⟨N, hN, hinj⟩ := hGi _ hz.2.1
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  have hVN : IsOpen (V ∩ N') := hV.inter hN'o
  have hU : IsOpen (pbDom G (V ∩ N') p) := isOpen_pbDom hVN (hGc.mono inter_subset_left) p
  have hzU : z ∈ pbDom G (V ∩ N') p := ⟨hz.1, ⟨hz.2.1, hxN'⟩, hz.2.2⟩
  have hsub : pbDom G (V ∩ N') p ⊆ pbDom G V p := fun w hw => ⟨hw.1, hw.2.1.1, hw.2.2⟩
  refine deriv_ne_zero_of_injOn hU ((differentiableOn_pbLocal hGd p).mono hsub) ?_ hzU
  intro z₁ h₁ z₂ h₂ heq
  have e1 : G ((chartAt ℂ p).symm z₁) = G ((chartAt ℂ p).symm z₂) :=
    (chartAt ℂ (G p)).injOn h₁.2.2 h₂.2.2 heq
  have e2 : (chartAt ℂ p).symm z₁ = (chartAt ℂ p).symm z₂ :=
    hinj (hN'N h₁.2.1.2) (hN'N h₂.2.1.2) e1
  exact (chartAt ℂ p).symm.injOn h₁.1 h₂.1 e2

/-- **Transfer of a local identity `r = c · G^* q` between charts.** -/
theorem eventually_eq_pbQD_transfer {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {c : ℂ} {p p' x : Y} (hxV : x ∈ V)
    (hxp : x ∈ (chartAt ℂ p).source) (hxp' : x ∈ (chartAt ℂ p').source)
    (hGp : G x ∈ (chartAt ℂ (G p)).source) (hGp' : G x ∈ (chartAt ℂ (G p')).source)
    (h : ∀ᶠ z in 𝓝 (chartAt ℂ p x), r p z = c * pbQD q G p z) :
    ∀ᶠ w in 𝓝 (chartAt ℂ p' x), r p' w = c * pbQD q G p' w := by
  set τ := chartTransition p p' with hτ
  set w₀ := chartAt ℂ p' x with hw₀
  have hw₀t : w₀ ∈ (chartAt ℂ p').target := (chartAt ℂ p').map_source hxp'
  have hsw₀ : (chartAt ℂ p').symm w₀ = x := (chartAt ℂ p').left_inv hxp'
  have hτw₀ : τ w₀ = chartAt ℂ p x := by simp only [hτ, chartTransition, hsw₀]
  have hτc : ContinuousAt τ w₀ :=
    (s23_transition_differentiableAt p p' hw₀t (by rw [hsw₀]; exact hxp)).continuousAt
  have h' : ∀ᶠ w in 𝓝 w₀, r p (τ w) = c * pbQD q G p (τ w) :=
    hτc.tendsto.eventually (p := fun z => r p z = c * pbQD q G p z) (by rw [hτw₀]; exact h)
  have hO : IsOpen ((chartAt ℂ p).source ∩
      (V ∩ G ⁻¹' ((chartAt ℂ (G p)).source ∩ (chartAt ℂ (G p')).source))) :=
    (chartAt ℂ p).open_source.inter (hGc.isOpen_inter_preimage hV
      ((chartAt ℂ (G p)).open_source.inter (chartAt ℂ (G p')).open_source))
  have hN : (chartAt ℂ p').target ∩ (chartAt ℂ p').symm ⁻¹' ((chartAt ℂ p).source ∩
      (V ∩ G ⁻¹' ((chartAt ℂ (G p)).source ∩ (chartAt ℂ (G p')).source))) ∈ 𝓝 w₀ :=
    ((chartAt ℂ p').isOpen_inter_preimage_symm hO).mem_nhds
      ⟨hw₀t, by rw [mem_preimage, hsw₀]; exact ⟨hxp, hxV, hGp, hGp'⟩⟩
  filter_upwards [h', hN] with w hw hwN
  obtain ⟨hwt, hwp, hwV, hwG, hwG'⟩ := hwN
  have hwD : w ∈ pbDom G V p' := ⟨hwt, hwV, hwG'⟩
  rw [s26u_law hr p' p hwt hwp, pbQD_law hq hV hGc hGd hwD hwp hwG, ← hτ, hw]
  ring

/-- Equality to a fixed multiple of the pulled-back differential on one
chart germ continues across the preconnected holomorphic domain. -/
theorem eq_const_mul_pbQD_of_eventuallyEq {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X} {V : Set Y}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hGc : ContinuousOn G V)
    (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {p : Y} (hpV : p ∈ V)
    {c : ℂ} (hcp : ∀ᶠ z in 𝓝 (chartAt ℂ p p), r p z = c * pbQD q G p z) :
    ∀ p' ∈ V, ∀ z ∈ pbDom G V p', r p' z = c * pbQD q G p' z := by
  have hr' : IsDiffFamily 2 0 r ∧ ∀ x : Y, DifferentiableOn ℂ (r x) (chartAt ℂ x).target := hr
  have hself : ∀ x ∈ V, chartAt ℂ x x ∈ pbDom G V x := fun x hx =>
    chart_mem_pbDom (mem_chart_source ℂ x) hx (mem_chart_source ℂ (G x))
  set E : Set Y := {x | x ∈ V ∧ ∀ᶠ z in 𝓝 (chartAt ℂ x x), r x z = c * pbQD q G x z} with hE
  have hEo : IsOpen E := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hx.2
    have hMo : IsOpen ((chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' O ∩
        (V ∩ G ⁻¹' (chartAt ℂ (G x)).source)) :=
      ((chartAt ℂ x).isOpen_inter_preimage hOo).inter
        (hGc.isOpen_inter_preimage hV (chartAt ℂ (G x)).open_source)
    refine ⟨_, fun x' hx' => ?_, hMo, ⟨⟨mem_chart_source ℂ x, hxO⟩, hx.1, mem_chart_source ℂ (G x)⟩⟩
    obtain ⟨⟨hx's, hx'O⟩, hx'V, hx'G⟩ := hx'
    refine ⟨hx'V, ?_⟩
    have hloc : ∀ᶠ z in 𝓝 (chartAt ℂ x x'), r x z = c * pbQD q G x z :=
      Filter.eventually_of_mem (hOo.mem_nhds hx'O) fun z hz => hO hz
    exact eventually_eq_pbQD_transfer hq hr hV hGc hGd hx'V hx's (mem_chart_source ℂ x') hx'G
      (mem_chart_source ℂ (G x')) hloc
  have hEcl : closure E ∩ V ⊆ E := by
    rintro x ⟨hxc, hxV⟩
    refine ⟨hxV, ?_⟩
    have hDo := isOpen_pbDom hV hGc x
    have hxD := hself x hxV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo _ hxD
    set B := Metric.ball (chartAt ℂ x x) ε with hB
    have hMo : IsOpen ((chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' B ∩
        (V ∩ G ⁻¹' (chartAt ℂ (G x)).source)) :=
      ((chartAt ℂ x).isOpen_inter_preimage Metric.isOpen_ball).inter
        (hGc.isOpen_inter_preimage hV (chartAt ℂ (G x)).open_source)
    obtain ⟨x', ⟨⟨hx's, hx'B⟩, hx'V, hx'G⟩, hx'E⟩ := mem_closure_iff.1 hxc _ hMo
      ⟨⟨mem_chart_source ℂ x, Metric.mem_ball_self hε⟩, hxV, mem_chart_source ℂ (G x)⟩
    have hloc := eventually_eq_pbQD_transfer hq hr hV hGc hGd (c := c) hx'V
      (mem_chart_source ℂ x') hx's (mem_chart_source ℂ (G x')) hx'G hx'E.2
    have hA1 : AnalyticOnNhd ℂ (r x) B :=
      ((hr'.2 x).mono fun w hw => (hball hw).1).analyticOnNhd Metric.isOpen_ball
    have hA2 : AnalyticOnNhd ℂ (fun z => c * pbQD q G x z) B :=
      (((differentiableOn_pbQD hq hV hGc hGd x).mono hball).const_mul _).analyticOnNhd
        Metric.isOpen_ball
    have heq := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 (convex_ball _ _).isPreconnected
      hx'B hloc
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ hε) heq
  have hVE : V ⊆ E := hVc.subset_of_closure_inter_subset hEo ⟨p, hpV, hpV, hcp⟩ hEcl
  intro p' _ z hz
  have hxV : (chartAt ℂ p').symm z ∈ V := hz.2.1
  have hloc := eventually_eq_pbQD_transfer hq hr hV hGc hGd hxV
    (mem_chart_source ℂ _) ((chartAt ℂ p').map_target hz.1) (mem_chart_source ℂ _) hz.2.2
    (hVE hxV).2
  have := hloc.self_of_nhds
  rwa [(chartAt ℂ p').right_inv hz.1] at this


/-- **SD3: the constant ratio.** If `r` has the phase of `G^* q` almost everywhere near every
point of a connected open `V` on which `G` is a local biholomorphism, then `r = c · G^* q` on `V`
for a constant `c > 0`. -/
theorem exists_const_of_phase [T2Space X] [ConnectedSpace X] {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hq0 : q ≠ 0) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X}
    {V : Set Y} (hV : IsOpen V) (hVc : IsPreconnected V) (hVne : V.Nonempty)
    (hGc : ContinuousOn G V) (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hGi : ∀ p ∈ V, ∃ N ∈ 𝓝 p, InjOn G N)
    (hph : ∀ p ∈ V, ∃ N ∈ 𝓝 (chartAt ℂ p p), ∀ᵐ z ∂volume, z ∈ N →
      conj (r p z) / (‖r p z‖ : ℂ) = conj (pbQD q G p z) / (‖pbQD q G p z‖ : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = c * pbQD q G p z := by
  have hr' : IsDiffFamily 2 0 r ∧ ∀ x : Y, DifferentiableOn ℂ (r x) (chartAt ℂ x).target := hr
  have hself : ∀ x ∈ V, chartAt ℂ x x ∈ pbDom G V x := fun x hx =>
    chart_mem_pbDom (mem_chart_source ℂ x) hx (mem_chart_source ℂ (G x))
  -- Step B: a point where `G^* q` does not vanish
  obtain ⟨p₀, hp₀⟩ := hVne
  have hgood : ∃ p ∈ V, pbQD q G p (chartAt ℂ p p) ≠ 0 := by
    set z₀ := chartAt ℂ p₀ p₀ with hz₀
    set g := pbLocal G p₀ with hg
    have hz₀D := hself p₀ hp₀
    have hDo := isOpen_pbDom hV hGc p₀
    have hw₀t : g z₀ ∈ (chartAt ℂ (G p₀)).target := pbLocal_mapsTo hz₀D
    have hgz₀ : g z₀ = chartAt ℂ (G p₀) (G p₀) := by
      simp only [hg, pbLocal, Function.comp_apply, hz₀, (chartAt ℂ p₀).left_inv
        (mem_chart_source ℂ p₀)]
    have hfr : ∃ᶠ y in 𝓝 ((chartAt ℂ (G p₀)).symm (g z₀)), IsRegularPoint q y := by
      rw [hgz₀, (chartAt ℂ (G p₀)).left_inv (mem_chart_source ℂ (G p₀))]
      exact s26u_frequently_regular hq hq0 (G p₀)
    have hne := s26u_eventually_ne_zero hq (G p₀) hw₀t hfr
    -- `g` maps a punctured neighbourhood of `z₀` into a punctured neighbourhood of `g z₀`
    obtain ⟨N, hN, hinj⟩ := hGi _ hp₀
    obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
    have hUo : IsOpen (pbDom G (V ∩ N') p₀) :=
      isOpen_pbDom (hV.inter hN'o) (hGc.mono inter_subset_left) p₀
    have hz₀U : z₀ ∈ pbDom G (V ∩ N') p₀ :=
      chart_mem_pbDom (mem_chart_source ℂ p₀) ⟨hp₀, hxN'⟩ (mem_chart_source ℂ (G p₀))
    have hgc : ContinuousAt g z₀ :=
      ((differentiableOn_pbLocal hGd p₀).differentiableAt (hDo.mem_nhds hz₀D)).continuousAt
    have hT : Tendsto g (𝓝[≠] z₀) (𝓝[≠] (g z₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hgc.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hUo.mem_nhds hz₀U)] with z hz hzU
      intro hgz
      apply hz
      have e1 : G ((chartAt ℂ p₀).symm z) = G ((chartAt ℂ p₀).symm z₀) :=
        (chartAt ℂ (G p₀)).injOn hzU.2.2 hz₀U.2.2 hgz
      have e2 := hinj (hN'N hzU.2.1.2) (hN'N hz₀U.2.1.2) e1
      exact (chartAt ℂ p₀).symm.injOn hzU.1 hz₀U.1 e2
    have hev : ∀ᶠ z in 𝓝[≠] z₀, z ∈ pbDom G V p₀ ∧ q (G p₀) (g z) ≠ 0 :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds hz₀D)) (hT.eventually hne)
    obtain ⟨z, hzD, hzq⟩ := hev.exists
    set p := (chartAt ℂ p₀).symm z with hp
    have hpV : p ∈ V := hzD.2.1
    have hz0 : pbQD q G p₀ z ≠ 0 :=
      mul_ne_zero hzq (pow_ne_zero 2 (deriv_pbLocal_ne_zero hV hGc hGd hGi hzD))
    refine ⟨p, hpV, fun h0 => hz0 ?_⟩
    rw [pbQD_law hq hV hGc hGd hzD (mem_chart_source ℂ p) (mem_chart_source ℂ (G p))]
    have : chartTransition p p₀ z = chartAt ℂ p p := rfl
    rw [this, h0, zero_mul]
  obtain ⟨p, hpV, hp0⟩ := hgood
  -- Step C: the constant at `p`
  obtain ⟨c, hc, hcp⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p), r p z = c * pbQD q G p z := by
    obtain ⟨N, hN, hae⟩ := hph p hpV
    have hDo := isOpen_pbDom hV hGc p
    have hpD := hself p hpV
    have hPc : ContinuousAt (pbQD q G p) (chartAt ℂ p p) :=
      ((differentiableOn_pbQD hq hV hGc hGd p).differentiableAt (hDo.mem_nhds hpD)).continuousAt
    have hM : N ∩ pbDom G V p ∩ {w | pbQD q G p w ≠ 0} ∈ 𝓝 (chartAt ℂ p p) :=
      inter_mem (inter_mem hN (hDo.mem_nhds hpD)) (hPc.eventually_ne hp0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hM
    have hsubD : Metric.ball (chartAt ℂ p p) ε ⊆ pbDom G V p := fun w hw => (hball hw).1.2
    obtain ⟨c, hc, hcB⟩ := exists_pos_const_of_ae_phase_eq (B := Metric.ball (chartAt ℂ p p) ε)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨_, Metric.mem_ball_self hε⟩
      ((hr'.2 p).mono fun w hw => (hsubD hw).1)
      ((differentiableOn_pbQD hq hV hGc hGd p).mono hsubD) (fun w hw => (hball hw).2)
      (by filter_upwards [hae] with w hw hwB; exact hw (hball hwB).1.1)
    exact ⟨c, hc, Filter.eventually_of_mem (Metric.ball_mem_nhds _ hε) hcB⟩
  exact ⟨c, hc, eq_const_mul_pbQD_of_eventuallyEq hq hr hV hVc hGc hGd hpV hcp⟩

end Manifold

section Phase

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y₃ : Type*} [TopologicalSpace Y₃] [ChartedSpace ℂ Y₃] [IsManifold 𝓘(ℂ) ω Y₃]
  {X₃ : Type*} [TopologicalSpace X₃] [ChartedSpace ℂ X₃] [IsManifold 𝓘(ℂ) ω X₃]

/-- An open neighbourhood of `chartAt p p` on which `pbLocal G p` is injective. -/
theorem exists_injOn_pbLocal {G : Y → X} {V : Set Y} (hV : IsOpen V) (hGc : ContinuousOn G V)
    (hGi : ∀ p ∈ V, ∃ N ∈ 𝓝 p, InjOn G N) {p : Y} (hp : p ∈ V) :
    ∃ V' ⊆ V, IsOpen V' ∧ p ∈ V' ∧ InjOn (pbLocal G p) (pbDom G V' p) := by
  obtain ⟨N, hN, hinj⟩ := hGi p hp
  obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
  refine ⟨V ∩ N', inter_subset_left, hV.inter hN'o, ⟨hp, hpN'⟩, ?_⟩
  intro z₁ h₁ z₂ h₂ heq
  have e1 : G ((chartAt ℂ p).symm z₁) = G ((chartAt ℂ p).symm z₂) :=
    (chartAt ℂ (G p)).injOn h₁.2.2 h₂.2.2 heq
  have e2 : (chartAt ℂ p).symm z₁ = (chartAt ℂ p).symm z₂ :=
    hinj (hN'N h₁.2.1.2) (hN'N h₂.2.1.2) e1
  exact (chartAt ℂ p).symm.injOn h₁.1 h₂.1 e2

/-- **SD2 on surfaces: the phase identity.** Let `G₃ ∘ L = C ∘ G` on `V`, with `G`, `G₃` local
biholomorphisms. Let the complex dilatations of `L` and `C` be `k r̄/|r|` and `k q̄/|q|` almost
everywhere, with `k ≠ 0`. Then `r` has the phase of `G^* q` almost everywhere near every point
of `V`. -/
theorem exists_ae_phase_eq {G : Y → X} {G₃ : Y₃ → X₃} {L : Y ≃ₜ Y₃} {C : X ≃ₜ X₃} {V : Set Y}
    {V₃ : Set Y₃} (hV : IsOpen V) (hV₃ : IsOpen V₃) (hLV : MapsTo L V V₃)
    (hGc : ContinuousOn G V) (hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hGi : ∀ p ∈ V, ∃ N ∈ 𝓝 p, InjOn G N)
    (hG₃c : ContinuousOn G₃ V₃) (hG₃d : ∀ p ∈ V₃, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G₃ p)
    (hG₃i : ∀ p ∈ V₃, ∃ N ∈ 𝓝 p, InjOn G₃ N) (hcomm : ∀ x ∈ V, G₃ (L x) = C (G x))
    {k : ℝ} (hk : k ≠ 0) {r : Y → ℂ → ℂ} {q : X → ℂ → ℂ}
    (hL : ∀ p : Y, ∀ᵐ z ∂(volume.restrict (localMapDomain L p)),
      complexDilatation (localMapExpr L p) z = (k : ℂ) * conj (r p z) / (‖r p z‖ : ℂ))
    (hC : ∀ y : X, ∀ᵐ w ∂(volume.restrict (localMapDomain C y)),
      complexDilatation (localMapExpr C y) w = (k : ℂ) * conj (q y w) / (‖q y w‖ : ℂ))
    {p : Y} (hp : p ∈ V) :
    ∃ N ∈ 𝓝 (chartAt ℂ p p), ∀ᵐ z ∂volume, z ∈ N →
      conj (r p z) / (‖r p z‖ : ℂ) = conj (pbQD q G p z) / (‖pbQD q G p z‖ : ℂ) := by
  set x₃ := L p with hx₃
  have hx₃V : x₃ ∈ V₃ := hLV hp
  have hbase : G₃ x₃ = C (G p) := hcomm p hp
  -- injectivity domains
  obtain ⟨V', hV'V, hV'o, hpV', hinj₁⟩ := exists_injOn_pbLocal hV hGc hGi hp
  obtain ⟨V₃', hV₃'V, hV₃'o, hx₃V', hinj₃⟩ := exists_injOn_pbLocal hV₃ hG₃c hG₃i hx₃V
  set U₃ := pbDom G₃ V₃' x₃ with hU₃
  have hU₃o : IsOpen U₃ := isOpen_pbDom hV₃'o (hG₃c.mono hV₃'V) x₃
  have hg₃d : DifferentiableOn ℂ (pbLocal G₃ x₃) U₃ :=
    (differentiableOn_pbLocal hG₃d x₃).mono fun w hw => ⟨hw.1, hV₃'V hw.2.1, hw.2.2⟩
  have hg₁d : DifferentiableOn ℂ (pbLocal G p) (pbDom G V' p) :=
    (differentiableOn_pbLocal hGd p).mono fun w hw => ⟨hw.1, hV'V hw.2.1, hw.2.2⟩
  -- the domain `U`
  have hW₃o : IsOpen (V₃' ∩ G₃ ⁻¹' (chartAt ℂ (G₃ x₃)).source) :=
    (hG₃c.mono hV₃'V).isOpen_inter_preimage hV₃'o (chartAt ℂ (G₃ x₃)).open_source
  set U := pbDom G V' p ∩ localMapDomain L p ∩
    ((chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (L ⁻¹' (V₃' ∩ G₃ ⁻¹' (chartAt ℂ (G₃ x₃)).source)))
    with hU
  have hUo : IsOpen U :=
    ((isOpen_pbDom hV'o (hGc.mono hV'V) p).inter (s23_localMapDomain_isOpen L.continuous p)).inter
      ((chartAt ℂ p).isOpen_inter_preimage_symm (hW₃o.preimage L.continuous))
  have hpU : chartAt ℂ p p ∈ U := by
    have hs : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
    have ht : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
    refine ⟨⟨chart_mem_pbDom (mem_chart_source ℂ p) hpV' (mem_chart_source ℂ (G p)), ht, ?_⟩,
      ht, ?_⟩
    · rw [mem_preimage, hs]; exact mem_chart_source ℂ (L p)
    · rw [mem_preimage, hs]; exact ⟨hx₃V', mem_chart_source ℂ _⟩
  refine ⟨U, hUo.mem_nhds hpU, ?_⟩
  -- facts on `U`
  have hUfacts : ∀ z ∈ U, (chartAt ℂ p).symm z ∈ V ∧
      L ((chartAt ℂ p).symm z) ∈ (chartAt ℂ x₃).source ∧
      L ((chartAt ℂ p).symm z) ∈ V₃' ∧ G₃ (L ((chartAt ℂ p).symm z)) ∈ (chartAt ℂ (G₃ x₃)).source ∧
      G ((chartAt ℂ p).symm z) ∈ (chartAt ℂ (G p)).source := by
    intro z hz
    exact ⟨hV'V hz.1.1.2.1, hz.1.2.2, hz.2.2.1, hz.2.2.2, hz.1.1.2.2⟩
  have hℓU : MapsTo (localMapExpr L p) U U₃ := by
    intro z hz
    obtain ⟨-, hLs, hLV', hLG, -⟩ := hUfacts z hz
    refine ⟨(chartAt ℂ x₃).map_source hLs, ?_, ?_⟩
    · show (chartAt ℂ x₃).symm (chartAt ℂ (L p) (L ((chartAt ℂ p).symm z))) ∈ V₃'
      rw [← hx₃, (chartAt ℂ x₃).left_inv hLs]; exact hLV'
    · show G₃ ((chartAt ℂ x₃).symm (chartAt ℂ (L p) (L ((chartAt ℂ p).symm z)))) ∈
        (chartAt ℂ (G₃ x₃)).source
      rw [← hx₃, (chartAt ℂ x₃).left_inv hLs]; exact hLG
  have hcomm' : ∀ z ∈ U, pbLocal G₃ x₃ (localMapExpr L p z) =
      localMapExpr C (G p) (pbLocal G p z) := by
    intro z hz
    obtain ⟨hxV, hLs, -, -, hGs⟩ := hUfacts z hz
    simp only [pbLocal, localMapExpr, Function.comp_apply]
    rw [← hx₃, (chartAt ℂ x₃).left_inv hLs, (chartAt ℂ (G p)).left_inv hGs, hcomm _ hxV, hbase]
  have hℓc : ContinuousOn (localMapExpr L p) U := by
    have h2 : ContinuousOn (L ∘ (chartAt ℂ p).symm) U :=
      L.continuous.comp_continuousOn
        ((chartAt ℂ p).continuousOn_symm.mono fun w hw => hw.1.2.1)
    exact (chartAt ℂ x₃).continuousOn.comp h2 fun w hw => hw.1.2.2
  -- dilatations
  have hμℓ : ∀ᵐ z ∂volume, z ∈ U → complexDilatation (localMapExpr L p) z =
      (k : ℂ) * conj (r p z) / (‖r p z‖ : ℂ) := by
    have h := (ae_restrict_iff' (s23_localMapDomain_isOpen L.continuous p).measurableSet).1 (hL p)
    filter_upwards [h] with z hz hzU
    exact hz hzU.1.2
  have hμγ : ∀ᵐ w ∂volume, w ∈ pbLocal G p '' U → complexDilatation (localMapExpr C (G p)) w =
      (k : ℂ) * conj (q (G p) w) / (‖q (G p) w‖ : ℂ) := by
    have h := (ae_restrict_iff' (s23_localMapDomain_isOpen C.continuous (G p)).measurableSet).1
      (hC (G p))
    filter_upwards [h] with w hw hwU
    refine hw ?_
    obtain ⟨z, hz, rfl⟩ := hwU
    obtain ⟨hxV, -, -, hG₃s, hGs⟩ := hUfacts z hz
    refine ⟨(chartAt ℂ (G p)).map_source hGs, ?_⟩
    show C ((chartAt ℂ (G p)).symm (chartAt ℂ (G p) (G ((chartAt ℂ p).symm z)))) ∈
      (chartAt ℂ (C (G p))).source
    rw [(chartAt ℂ (G p)).left_inv hGs, ← hcomm _ hxV, ← hbase]
    exact hG₃s
  have hmain := ae_phase_eq (R := r p) (Q := q (G p)) hUo hU₃o (hg₁d.mono fun z hz => hz.1.1)
    (hinj₁.mono fun z hz => hz.1.1) hg₃d hinj₃ hℓc hℓU hcomm' hμℓ hμγ
  filter_upwards [hmain] with z hz hzU
  have h := hz hzU
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  simp only [mul_div_assoc] at h
  simpa [pbQD] using mul_left_cancel₀ hk' h

end Phase

end Thurston

end
