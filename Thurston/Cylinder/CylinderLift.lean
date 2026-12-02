module

public import Thurston.Cylinder.CylinderData
public import Thurston.Teichmuller.PullbackQuadDiff
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # Lifts of vertical cylinder charts (Stage 5, lifted cylinders)

Let `G : Y → X` be holomorphic and locally injective (for instance the iterate `f^k` on the regular
locus), `F` a vertical cylinder chart of `q` on `X`, and `Ft` a continuous lift, `G ∘ Ft = F`.

**Theorem** (`IsVerticalCylinderChart.lift`). `Ft` is a vertical cylinder chart of the pulled-back
differential `G^* q` (`pbQD q G`). A degree-`d` lift has period `dℓ`, so `exists_marked_tsum_le`
applied to `G^* q` gives the contribution `m/d` of the lifted cylinder.

**Proof.** In charts, `ψ = τ ∘ ψt`, where `ψ`, `ψt` are the chart expressions of `F`, `Ft` and
`τ = pbLocal G p` has nonzero derivative. So `ψt` is a local inverse of `τ` composed with `ψ`,
hence holomorphic. By the chain rule,
`(G^* q)(ψt) ψt'² = q(τ ψt) (τ' ψt')² = q(ψ) ψ'² = -1`.
-/

universe u v

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

theorem isOpen_flatStrip (w : ℝ) : IsOpen (flatStrip w) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A continuous lift into an open holomorphic covering locus is a vertical cylinder
chart of the pullback. -/
theorem IsVerticalCylinderChart.lift_on {q : X → ℂ → ℂ} {G : Y → X}
    {U : Set Y} (hU : IsOpen U)
    (hGd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hGi : ∀ p ∈ U, ∃ N ∈ 𝓝 p, InjOn G N)
    {F : ℂ → X} {Ft : ℂ → Y} {w : ℝ} (hF : IsVerticalCylinderChart q F w)
    (hFtU : MapsTo Ft (flatStrip w) U)
    (hFtc : ∀ v ∈ flatStrip w, ContinuousAt Ft v) (hlift : ∀ v ∈ flatStrip w, G (Ft v) = F v) :
    IsVerticalCylinderChart (pbQD q G) Ft w := by
  intro v hv
  have hso := isOpen_flatStrip w
  set p := Ft v with hp
  have hGp : G p = F v := hlift v hv
  obtain ⟨hFc, hψa, hnat⟩ := hF v hv
  set ψ : ℂ → ℂ := fun v' => chartAt ℂ (F v) (F v') with hψ
  set ψt : ℂ → ℂ := fun v' => chartAt ℂ p (Ft v') with hψt
  set τ := pbLocal G p with hτ
  have hGc : ContinuousOn G U := fun p hp => (hGd p hp).continuousAt.continuousWithinAt
  have hE : ∀ᶠ v' in 𝓝 v, v' ∈ flatStrip w ∧ Ft v' ∈ (chartAt ℂ p).source ∧
      F v' ∈ (chartAt ℂ (F v)).source ∧ AnalyticAt ℂ ψ v' := by
    filter_upwards [hso.mem_nhds hv,
      (hFtc v hv).preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
      hFc.preimage_mem_nhds ((chartAt ℂ (F v)).open_source.mem_nhds (mem_chart_source ℂ (F v))),
      hψa.eventually_analyticAt] with v' h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hτψ : ∀ v', Ft v' ∈ (chartAt ℂ p).source → v' ∈ flatStrip w → τ (ψt v') = ψ v' := by
    intro v' h1 h2
    simp only [hτ, pbLocal, hψt, hψ, Function.comp_apply]
    rw [(chartAt ℂ p).left_inv h1, hlift v' h2, hGp]
  have hdom : ∀ v', Ft v' ∈ (chartAt ℂ p).source → v' ∈ flatStrip w →
      F v' ∈ (chartAt ℂ (F v)).source → ψt v' ∈ pbDom G U p := by
    intro v' h1 h2 h3
    rw [show ψt v' = chartAt ℂ p (Ft v') from rfl]
    refine chart_mem_pbDom h1 (hFtU h2) ?_
    rwa [hlift v' h2, hGp]
  have hτo : IsOpen (pbDom G U p) := isOpen_pbDom hU hGc p
  have hτd : DifferentiableOn ℂ τ (pbDom G U p) := differentiableOn_pbLocal hGd p
  have hτne : ∀ z ∈ pbDom G U p, deriv τ z ≠ 0 := fun z hz =>
    deriv_pbLocal_ne_zero hU hGc hGd hGi hz
  have hdiff : ∀ᶠ v' in 𝓝 v, DifferentiableAt ℂ ψt v' := by
    filter_upwards [hE.eventually_nhds] with v' hv'
    obtain ⟨h1, h2, h3, h4⟩ := hv'.self_of_nhds
    have ha : ψt v' ∈ pbDom G U p := hdom v' h2 h1 h3
    have hτa : AnalyticAt ℂ τ (ψt v') :=
      Complex.analyticAt_iff_eventually_differentiableAt.2
        (Filter.mem_of_superset (hτo.mem_nhds ha) fun z hz => hτd.differentiableAt (hτo.mem_nhds hz))
    have hs : HasStrictDerivAt τ (deriv τ (ψt v')) (ψt v') := hτa.hasStrictDerivAt
    have hne := hτne _ ha
    have hψtc : ContinuousAt ψt v' :=
      ((chartAt ℂ p).continuousAt h2).comp (hFtc v' h1)
    have hloc : ψt =ᶠ[𝓝 v']
        (HasStrictDerivAt.localInverse τ (deriv τ (ψt v')) (ψt v') hs hne) ∘ ψ := by
      filter_upwards [hψtc.tendsto.eventually (hs.eventually_left_inverse hne), hv'] with y hy1 hy2
      obtain ⟨g1, g2, -, -⟩ := hy2
      rw [Function.comp_apply, ← hτψ y g2 g1]
      exact hy1.symm
    have hσd : DifferentiableAt ℂ
        (HasStrictDerivAt.localInverse τ (deriv τ (ψt v')) (ψt v') hs hne) (ψ v') := by
      rw [← hτψ v' h2 h1]
      exact (hs.to_localInverse hne).hasDerivAt.differentiableAt
    exact (hσd.comp v' h4.differentiableAt).congr_of_eventuallyEq hloc
  refine ⟨hFtc v hv, Complex.analyticAt_iff_eventually_differentiableAt.2 hdiff, ?_⟩
  filter_upwards [hE.eventually_nhds, hdiff, hnat] with v' hv' hd' hn'
  obtain ⟨h1, h2, h3, -⟩ := hv'.self_of_nhds
  have ha := hdom v' h2 h1 h3
  have hτd' : DifferentiableAt ℂ τ (ψt v') := hτd.differentiableAt (hτo.mem_nhds ha)
  have heqd : deriv ψ v' = deriv τ (ψt v') * deriv ψt v' := by
    rw [← deriv_comp v' hτd' hd']
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hv'] with y hy
    exact (hτψ y hy.2.1 hy.1).symm
  show q (G p) (τ (ψt v')) * deriv τ (ψt v') ^ 2 * deriv ψt v' ^ 2 = -1
  calc q (G p) (τ (ψt v')) * deriv τ (ψt v') ^ 2 * deriv ψt v' ^ 2
      = q (G p) (ψ v') * (deriv τ (ψt v') * deriv ψt v') ^ 2 := by rw [hτψ v' h2 h1]; ring
    _ = q (F v) (ψ v') * deriv ψ v' ^ 2 := by rw [hGp, heqd]
    _ = -1 := hn'

/-- Lifts of vertical cylinder charts are vertical cylinder charts of the pullback. -/
theorem IsVerticalCylinderChart.lift {q : X → ℂ → ℂ} {G : Y → X}
    (hGd : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) (hGi : ∀ p, ∃ N ∈ 𝓝 p, InjOn G N)
    {F : ℂ → X} {Ft : ℂ → Y} {w : ℝ} (hF : IsVerticalCylinderChart q F w)
    (hFtc : ∀ v ∈ flatStrip w, ContinuousAt Ft v) (hlift : ∀ v ∈ flatStrip w, G (Ft v) = F v) :
    IsVerticalCylinderChart (pbQD q G) Ft w :=
  hF.lift_on isOpen_univ (fun p _ => hGd p) (fun p _ => hGi p) (fun _ _ => trivial) hFtc hlift

/-- On the ambient surface the same lifted cylinder is vertical for `liftQD`. -/
theorem IsVerticalCylinderChart.liftQD_on {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    {U : Set Y} (hU : IsOpen U)
    (hGd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hGi : ∀ p ∈ U, ∃ N ∈ 𝓝 p, InjOn G N)
    {F : ℂ → X} {Ft : ℂ → Y} {w : ℝ} (hF : IsVerticalCylinderChart q F w)
    (hFtU : MapsTo Ft (flatStrip w) U)
    (hFtc : ∀ v ∈ flatStrip w, ContinuousAt Ft v) (hlift : ∀ v ∈ flatStrip w, G (Ft v) = F v) :
    IsVerticalCylinderChart (liftQD q G) Ft w := by
  intro v hv
  have hbase := hFtU hv
  obtain ⟨hc, ha, hn⟩ := hF.lift_on hU hGd hGi hFtU hFtc hlift v hv
  refine ⟨hc, ha, ?_⟩
  have hGtc : ContinuousAt (G ∘ Ft) v := (hGd _ hbase).continuousAt.comp hc
  filter_upwards [hn, (isOpen_flatStrip w).mem_nhds hv,
    hc.eventually ((chartAt ℂ (Ft v)).open_source.mem_nhds (mem_chart_source ℂ (Ft v))),
    hGtc.eventually ((chartAt ℂ (G (Ft v))).open_source.mem_nhds (mem_chart_source ℂ (G (Ft v))))]
    with v' hv' hvs hsrc hGsrc
  have hsrc' : (chartAt ℂ (Ft v)).symm (chartAt ℂ (Ft v) (Ft v')) = Ft v' :=
    (chartAt ℂ (Ft v)).left_inv hsrc
  have hq' : liftQD q G (Ft v) (chartAt ℂ (Ft v) (Ft v')) =
      pbQD q G (Ft v) (chartAt ℂ (Ft v) (Ft v')) :=
    liftQD_eq_target_chart hq ((chartAt ℂ (Ft v)).map_source hsrc)
      (hsrc'.symm ▸ hGd _ (hFtU hvs)) (hsrc'.symm ▸ hGsrc)
  rwa [hq']

theorem convex_flatStrip (w : ℝ) : Convex ℝ (flatStrip w) :=
  (convex_Ioo (0 : ℝ) w).linear_preimage Complex.imLm

/-- **Cylinder charts lift through coverings.** The strip is simply connected, so a continuous
`F` with values in the covered set lifts through `G`, with any prescribed lift at one point. -/
theorem exists_strip_lift_of_coveringOn {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {G : Y → X} {s : Set X} (hcov : IsCoveringMapOn G s) {F : ℂ → X} {w : ℝ}
    (hFc : ContinuousOn F (flatStrip w)) (hFs : ∀ v ∈ flatStrip w, F v ∈ s) {v₀ : ℂ}
    (hv₀ : v₀ ∈ flatStrip w) {y₀ : Y} (hy₀ : G y₀ = F v₀) :
    ∃ Ft : ℂ → Y, Ft v₀ = y₀ ∧ (∀ v ∈ flatStrip w, ContinuousAt Ft v) ∧
      ∀ v ∈ flatStrip w, G (Ft v) = F v := by
  classical
  haveI : ContractibleSpace (flatStrip w) := (convex_flatStrip w).contractibleSpace ⟨v₀, hv₀⟩
  haveI : LocallyPathConnectedSpace (flatStrip w) := (isOpen_flatStrip w).locallyPathConnectedSpace
  let f : C(flatStrip w, X) := ⟨fun v => F v, hFc.restrict⟩
  obtain ⟨L, ⟨hL0, hLG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f (a₀ := ⟨v₀, hv₀⟩)
    hy₀ fun v => hFs v v.2
  refine ⟨fun v => if h : v ∈ flatStrip w then L ⟨v, h⟩ else y₀, by simp [hv₀, hL0], ?_, ?_⟩
  · intro v hv
    have hso := isOpen_flatStrip w
    have : ContinuousOn (fun v => if h : v ∈ flatStrip w then L ⟨v, h⟩ else y₀) (flatStrip w) := by
      rw [continuousOn_iff_continuous_restrict]
      convert L.continuous using 1
      funext v; simp [v.2]
    exact this.continuousAt (hso.mem_nhds hv)
  · intro v hv
    simp only [hv, dite_true]
    exact congrFun hLG ⟨v, hv⟩

/-- A closed lift of one turn sequence in a strip gives a positive integral circumference
multiple. The corresponding translations are exactly the identifications of the lifted strip. -/
theorem exists_period_of_closed_strip_lift {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace ℂ X] {G : Y → X} (hcov : IsCoveringMap G) {F : ℂ → X} {Ft : ℂ → Y} {w ℓ : ℝ}
    (hFt : ContinuousOn Ft (flatStrip w))
    (hcomp : ∀ v ∈ flatStrip w, G (Ft v) = F v)
    (hper : ∀ v ∈ flatStrip w, F (v + ℓ) = F v)
    (hinj : ∀ v ∈ flatStrip w, ∀ v' ∈ flatStrip w, F v = F v' →
      ∃ m : ℤ, v' = v + m * ℓ)
    {v₀ : ℂ} (hv₀ : v₀ ∈ flatStrip w)
    {m₀ : ℤ} (hm₀ : m₀ ≠ 0) (hclosed : Ft (v₀ + m₀ * ℓ) = Ft v₀) :
    ∃ d : ℕ, 0 < d ∧ (∀ v ∈ flatStrip w, Ft (v + ((d : ℝ) * ℓ : ℝ)) = Ft v) ∧
      (∀ v ∈ flatStrip w, ∀ v' ∈ flatStrip w, Ft v = Ft v' →
        ∃ n : ℤ, v' = v + n * ((d : ℝ) * ℓ : ℝ)) := by
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∀ v ∈ flatStrip w, Ft (v + m * ℓ) = Ft v}
      zero_mem' := by intro v hv; simp
      add_mem' := by
        intro m n hm hn v hv
        change Ft (v + ((m + n : ℤ) : ℂ) * ℓ) = Ft v
        rw [show v + ((m + n : ℤ) : ℂ) * ℓ = (v + m * ℓ) + n * ℓ by push_cast; ring,
          hn _ (flatStrip_add_int_mul hv m ℓ), hm v hv]
      neg_mem' := by
        intro m hm v hv
        have h := hm (v + (-m : ℤ) * ℓ) (flatStrip_add_int_mul hv (-m) ℓ)
        have he : v + ((-m : ℤ) : ℂ) * ℓ + m * ℓ = v := by push_cast; ring
        rw [he] at h
        exact h.symm }
  have hglobal (m : ℤ) {v : ℂ} (hv : v ∈ flatStrip w) (he : Ft (v + m * ℓ) = Ft v) :
      m ∈ H := by
    have hshift : ContinuousOn (fun z : ℂ => z + m * ℓ) (flatStrip w) :=
      (continuous_id.add continuous_const).continuousOn
    refine hcov.eqOn_of_comp_eqOn (convex_flatStrip w).isPreconnected
      (hFt.comp hshift (fun z hz => flatStrip_add_int_mul hz m ℓ)) hFt ?_ hv he
    intro z hz
    change G (Ft (z + m * ℓ)) = G (Ft z)
    rw [hcomp _ (flatStrip_add_int_mul hz m ℓ), periodic_int_of_strip hper m z hz, hcomp z hz]
  obtain ⟨a, ha⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  have ha' : AddSubgroup.zmultiples a = H := by simpa [zsmul_eq_mul] using ha
  have hd : AddSubgroup.zmultiples (a.natAbs : ℤ) = H := (Int.zmultiples_natAbs a).trans ha'
  have hm : m₀ ∈ H := hglobal m₀ hv₀ hclosed
  have ha0 : a ≠ 0 := by
    intro hz
    rw [← ha', hz, Int.mem_zmultiples_iff, zero_dvd_iff] at hm
    exact hm₀ hm
  have hval : ((a.natAbs : ℤ) : ℂ) = (a.natAbs : ℂ) := Int.cast_natCast _
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_, ?_⟩
  · have haH : (a.natAbs : ℤ) ∈ H := by rw [← hd, Int.mem_zmultiples_iff]
    intro v hv
    simpa only [hval, Complex.ofReal_mul, Complex.ofReal_natCast] using haH v hv
  · intro v hv v' hv' he
    obtain ⟨m, hm⟩ := hinj v hv v' hv' (by rw [← hcomp v hv, ← hcomp v' hv', he])
    have hmem : m ∈ H := hglobal m hv (hm ▸ he.symm)
    rw [← hd, Int.mem_zmultiples_iff] at hmem
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    rw [hm, hn, Int.cast_mul, hval, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring

/-- A closed strip lift under a holomorphic covering gives a flat cylinder of unchanged
width and circumference multiplied by a positive integer. -/
theorem FlatCylChart.exists_closed_lift {q : X → ℂ → ℂ} (D : FlatCylChart q)
    {G : Y → X} (hcov : IsCoveringMap G) (hG : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {Ft : ℂ → Y} (hFtc : ∀ v ∈ flatStrip D.w, ContinuousAt Ft v)
    (hcomp : ∀ v ∈ flatStrip D.w, G (Ft v) = D.F v)
    {v₀ : ℂ} (hv₀ : v₀ ∈ flatStrip D.w) {m₀ : ℤ} (hm₀ : m₀ ≠ 0)
    (hclosed : Ft (v₀ + m₀ * D.ℓ) = Ft v₀) :
    ∃ (d : ℕ) (Dt : FlatCylChart (pbQD q G)), 0 < d ∧
      Dt.F = Ft ∧ Dt.w = D.w ∧ Dt.ℓ = d * D.ℓ := by
  obtain ⟨d, hd, hper, hinj⟩ := exists_period_of_closed_strip_lift hcov
    (fun v hv => (hFtc v hv).continuousWithinAt) hcomp D.per D.inj hv₀ hm₀ hclosed
  have hGi (p : Y) : ∃ N ∈ 𝓝 p, InjOn G N := by
    obtain ⟨N, hN, hp, hi⟩ := hcov.isLocalHomeomorph.isLocallyInjective p
    exact ⟨N, hN.mem_nhds hp, hi⟩
  exact ⟨d, ⟨Ft, D.w, d * D.ℓ, D.hw, mul_pos (Nat.cast_pos.2 hd) D.hℓ,
    hper, hinj, D.vert.lift hG hGi hFtc hcomp⟩, hd, rfl, rfl, rfl⟩

/-- If the projected loop has a nonclosing strip parameter, the closed loop upstairs
is contained in a finite-period lift of the flat cylinder. -/
theorem FlatCylChart.exists_closed_lift_containing_loop {q : X → ℂ → ℂ} (D : FlatCylChart q)
    {G : Y → X} (hcov : IsCoveringMap G) (hG : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (γ : C(Icc (0 : ℝ) 1, Y))
    (v : C(Icc (0 : ℝ) 1, ℂ))
    (hloop : γ ⟨1, right_mem_Icc.2 zero_le_one⟩ = γ ⟨0, left_mem_Icc.2 zero_le_one⟩)
    (hv : ∀ t, v t ∈ flatStrip D.w) (hπ : ∀ t, G (γ t) = D.F (v t))
    (hne : v ⟨1, right_mem_Icc.2 zero_le_one⟩ ≠ v ⟨0, left_mem_Icc.2 zero_le_one⟩) :
    ∃ (d : ℕ) (Dt : FlatCylChart (pbQD q G)), 0 < d ∧ Dt.w = D.w ∧ Dt.ℓ = d * D.ℓ ∧
      (∀ z ∈ flatStrip Dt.w, G (Dt.F z) = D.F z) ∧
      range γ ⊆ Dt.F '' flatStrip Dt.w := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨Ft, hFt₀, hFtc, hcomp⟩ := exists_strip_lift_of_coveringOn
    (isCoveringMap_iff_isCoveringMapOn_univ.1 hcov)
    (fun z hz => (D.vert z hz).1.continuousWithinAt) (fun _ _ => mem_univ _)
    (hv t₀) (hπ t₀)
  have hc : Continuous (Ft ∘ v) := (show ContinuousOn Ft (flatStrip D.w) from
    fun z hz => (hFtc z hz).continuousWithinAt).comp_continuous v.continuous hv
  have heq : Ft ∘ v = γ := hcov.eq_of_comp_eq hc γ.continuous
    (funext fun t => (hcomp (v t) (hv t)).trans (hπ t).symm) t₀ hFt₀
  have hD : D.F (v t₀) = D.F (v t₁) := by
    rw [← hπ t₀, ← hπ t₁, hloop]
  obtain ⟨m, hm⟩ := D.inj (v t₀) (hv t₀) (v t₁) (hv t₁) hD
  have hne' : v t₁ ≠ v t₀ := hne
  have hm0 : m ≠ 0 := fun hm' =>
    hne' (by simpa only [hm', Int.cast_zero, zero_mul, add_zero] using hm)
  have hclosed : Ft (v t₀ + m * D.ℓ) = Ft (v t₀) := by
    rw [← hm]
    exact (congrFun heq t₁).trans (hloop.trans (congrFun heq t₀).symm)
  obtain ⟨d, Dt, hd, hF, hw, hℓ⟩ := D.exists_closed_lift hcov hG hFtc hcomp (hv t₀) hm0 hclosed
  refine ⟨d, Dt, hd, hw, hℓ, ?_, ?_⟩
  · intro z hz
    rw [hF]
    exact hcomp z (hw ▸ hz)
  · rintro _ ⟨t, rfl⟩
    exact ⟨v t, hw.symm ▸ hv t, by rw [hF]; exact congrFun heq t⟩

end Thurston
