module

public import Thurston.Cylinder.BoundedLift
public import Thurston.Analysis.BacktrackCost
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! # Case (e) of the length clause (ANSWER Q0014)

The limit circle `γ` (a loop on `[0, 1]`) meets both the covering locus `V` and its complement.
Choose `a₀ < t` with `γ [a₀, t) ⊆ V`, `γ t ∉ V` (using the loop condition to orient). The projection
`P ∘ γ` is a leaf path on compact subintervals of `[a₀, t)`.

* **Critical leaf** (`P ∘ γ` in the critical set on `[a₀, t)`): the weight is `⊤` there, and `γ`
  is not constant on `[a₀, t)` (else `γ t = γ a₀ ∈ V`), so `wLength_eq_top_of_top`.
* **Bi-infinite leaf** through `P (γ u)`: lift the trajectory `c` to `C`, flat times `θ_r` on
  `[u, r]` based at `0` (`leaf_lift_Icc`), `γ = C ∘ θ_r` there (`eq_lift_of_flat`). Bounded flat
  times contradict `γ t ∉ V` (`exists_lift_of_bounded`); unbounded flat times give infinite
  length by the trajectory costs (`wLength_eq_top_of_unbounded_family`, applied to `x ↦ C (-x)`
  in the downward direction).

The trajectory costs are a hypothesis (`hcost`), to be supplied by the dyadic cost lemmas for
the concrete weight.

* `eq_lift_of_flat`, `wLength_eq_top_case_e`.
* `s26v_trajAt_lift`: lifts of trajectories through local biholomorphisms (bridge for `hcost`).
* `dyadic_cost_le`, `exists_dyadic_cost`: the costs `κ` of `hcost` from a dyadic weight.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- **Uniqueness of lifts along flat times**: if `π ∘ γ = c ∘ θ` on `[s, r]` and `C` lifts `c`
with `C (θ s) = γ s`, then `γ = C ∘ θ` on `[s, r]`. -/
theorem eq_lift_of_flat {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V : Set Y}
    {π : V → X} (cov : IsCoveringMap π) {γ : ℝ → Y} {s r : ℝ} (hsr : s ≤ r)
    (hγ : ContinuousOn γ (Icc s r)) (hγV : ∀ u ∈ Icc s r, γ u ∈ V) {c : ℝ → X} (C : C(ℝ, V))
    (hCl : π ∘ C = c) {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc s r))
    (hθs : C (θ s) = ⟨γ s, hγV s ⟨le_rfl, hsr⟩⟩)
    (hproj : ∀ u (hu : u ∈ Icc s r), π ⟨γ u, hγV u hu⟩ = c (θ u)) :
    ∀ u (hu : u ∈ Icc s r), C (θ u) = ⟨γ u, hγV u hu⟩ := by
  have : PreconnectedSpace (Icc s r) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let g₁ : Icc s r → V := fun u => ⟨γ u, hγV u u.2⟩
  let g₂ : Icc s r → V := fun u => C (θ u)
  have hg₁ : Continuous g₁ := Continuous.subtype_mk hγ.domRestrict _
  have hg₂ : Continuous g₂ := C.continuous.comp hθc.domRestrict
  have heq : g₁ = g₂ := by
    refine cov.eq_of_comp_eq hg₁ hg₂ ?_ ⟨s, ⟨le_rfl, hsr⟩⟩ hθs.symm
    funext u
    show π ⟨γ u, _⟩ = (π ∘ C) (θ u)
    rw [hCl]
    exact hproj u u.2
  intro u hu
  exact (congrFun heq ⟨u, hu⟩).symm

/-- **Case (e)** (ANSWER Q0014): a loop meeting both `V` and its complement has infinite weighted
length, given the weight `⊤` on the lifted critical set and the trajectory costs. The covering is
only required over a set `R` of the base containing all bi-infinite trajectories (e.g. the nonzero
locus of `q`), so `V` may avoid the preimages of the zeros. -/
theorem wLength_eq_top_case_e {Y X : Type*} [MetricSpace Y] [TopologicalSpace X]
    [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {V : Set Y} (hV : IsOpen V) {π : V → X} {R : Set X} (hVR : ∀ v, π v ∈ R)
    (cov : IsCoveringMap fun v => (⟨π v, hVR v⟩ : R))
    (hcR : ∀ c : ℝ → X, (∀ t, s26v_IsTrajAt q c t) → ∀ t, c t ∈ R) {P : Y → X}
    (hP : ∀ y (h : y ∈ V), π ⟨y, h⟩ = P y) {w : Y → ℝ≥0∞}
    (hwE : ∀ y ∈ V, P y ∈ s26v_E q → w y = ⊤)
    (hcost : ∀ (c : ℝ → X) (C : C(ℝ, V)), (∀ t, s26v_IsTrajAt q c t) → π ∘ C = c →
      ∃ T : ℕ → ℝ, Monotone T ∧ 0 ≤ T 0 ∧ ∃ κ : ℝ≥0∞, κ ≠ 0 ∧
        ∀ j, κ ≤ wVarOn w (fun x => (C x : Y)) (Icc (T j) (T (j + 1))) ∧
          κ ≤ wVarOn w (fun x => (C (-x) : Y)) (Icc (T j) (T (j + 1))))
    (γ : C(Icc (0 : ℝ) 1, Y))
    (hloop : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨1, right_mem_Icc.2 zero_le_one⟩)
    (hleaf : ∀ s r (hsr : s ≤ r), 0 ≤ s → r ≤ 1 →
      (∀ v ∈ Icc s r, IccExtend zero_le_one γ v ∈ V) →
      IsLeafPath q (fun v => (P ∘ IccExtend zero_le_one γ) (projIcc s r hsr v)))
    (ha : ∃ a, γ a ∈ V) (hb : ∃ b, γ b ∉ V) : wLength w γ = ⊤ := by
  classical
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  set G : ℝ → Y := IccExtend zero_le_one γ with hGdef
  have hG : Continuous G := γ.continuous.comp continuous_projIcc
  have hGx : ∀ x : Icc (0 : ℝ) 1, G x = γ x := fun x => IccExtend_val _ _ x
  -- a point of `V` followed by a point outside
  obtain ⟨a₀, b₀, h0a, hab, hb1, haV, hbV⟩ :
      ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ 1 ∧ G a₀ ∈ V ∧ G b₀ ∉ V := by
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    by_cases h : ∃ b' : Icc (0 : ℝ) 1, a < b' ∧ γ b' ∉ V
    · obtain ⟨b', hab', hb'⟩ := h
      exact ⟨a, b', a.2.1, hab', b'.2.2, by rw [hGx]; exact ha, by rw [hGx]; exact hb'⟩
    · push Not at h
      have h1 : γ ⟨1, right_mem_Icc.2 zero_le_one⟩ ∈ V := by
        rcases (show (a : ℝ) ≤ 1 from a.2.2).lt_or_eq with hlt | heq
        · exact h _ hlt
        · have : a = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext heq
          rw [← this]
          exact ha
      have hb0 : (0 : ℝ) < b := by
        rcases (show (0 : ℝ) ≤ b from b.2.1).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          apply hb
          have : b = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext heq.symm
          rw [this, hloop]
          exact h1
      refine ⟨0, b, le_rfl, hb0, b.2.2, ?_, by rw [hGx]; exact hb⟩
      have h0 := hGx ⟨0, left_mem_Icc.2 zero_le_one⟩
      rw [hloop] at h0
      show G ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) ∈ V
      rw [h0]
      exact h1
  -- the first exit time `t`
  set F : Set ℝ := Icc a₀ b₀ ∩ G ⁻¹' Vᶜ with hF
  have hFc : IsClosed F := isClosed_Icc.inter (hV.isClosed_compl.preimage hG)
  have hFne : F.Nonempty := ⟨b₀, ⟨hab.le, le_rfl⟩, hbV⟩
  have hFbdd : BddBelow F := ⟨a₀, fun v hv => hv.1.1⟩
  set t := sInf F with ht_def
  have htF : t ∈ F := hFc.csInf_mem hFne hFbdd
  have hGt : G t ∉ V := htF.2
  have hat : a₀ < t := lt_of_le_of_ne htF.1.1 fun h => hGt (by rw [← h]; exact haV)
  have ht1 : t ≤ 1 := htF.1.2.trans hb1
  have hbefore : ∀ v ∈ Ico a₀ t, G v ∈ V := fun v hv => by
    by_contra hv'
    exact absurd (csInf_le hFbdd ⟨⟨hv.1, hv.2.le.trans htF.1.2⟩, hv'⟩) (not_le.2 hv.2)
  have hsub : ∀ s r, a₀ ≤ s → r < t → ∀ v ∈ Icc s r, G v ∈ V := fun s r hs hr v hv =>
    hbefore v ⟨hs.trans hv.1, hv.2.trans_lt hr⟩
  -- continuity of the projection
  have hPc : ContinuousOn P V := by
    rw [continuousOn_iff_continuous_restrict]
    have : V.domRestrict P = π := funext fun y => (hP y y.2).symm
    rw [this]
    exact continuous_subtype_val.comp cov.continuous
  have hηc : ∀ s r, (∀ v ∈ Icc s r, G v ∈ V) → ContinuousOn (P ∘ G) (Icc s r) :=
    fun s r h => hPc.comp hG.continuousOn h
  have hleaf' : ∀ s r (hsr : s ≤ r), a₀ ≤ s → r < t →
      IsLeafPath q (fun v => (P ∘ G) (projIcc s r hsr v)) := fun s r hsr hs hr =>
    hleaf s r hsr (h0a.trans hs) (hr.le.trans ht1) (hsub s r hs hr)
  by_cases hcrit : ∀ v ∈ Ico a₀ t, P (G v) ∈ s26v_E q
  · -- critical leaf: weight `⊤` on a nonconstant subarc
    obtain ⟨r, hr, hne⟩ : ∃ r ∈ Ico a₀ t, G r ≠ G a₀ := by
      by_contra hcon
      push Not at hcon
      apply hGt
      have hcl : G t ∈ closure (G '' Ico a₀ t) := by
        have htc : t ∈ closure (Ico a₀ t) := by
          rw [closure_Ico hat.ne]
          exact right_mem_Icc.2 hat.le
        exact hG.continuousAt.continuousWithinAt.mem_closure_image htc
      have hsub' : G '' Ico a₀ t ⊆ {G a₀} := by
        rintro _ ⟨v, hv, rfl⟩
        exact hcon v hv
      have := closure_mono hsub' hcl
      rw [closure_singleton, mem_singleton_iff] at this
      rw [this]
      exact haV
    let pa : Icc (0 : ℝ) 1 := ⟨a₀, h0a, hab.le.trans hb1⟩
    let pr : Icc (0 : ℝ) 1 := ⟨r, h0a.trans hr.1, hr.2.le.trans ht1⟩
    refine wLength_eq_top_of_top w γ (s := pa) (t := pr) (show a₀ ≤ r from hr.1)
      (fun x hx => ?_) ?_
    · have hx' : (x : ℝ) ∈ Ico a₀ t := ⟨hx.1, lt_of_le_of_lt hx.2 hr.2⟩
      rw [← hGx]
      exact hwE _ (hbefore _ hx') (hcrit _ hx')
    · rw [← hGx, ← hGx]
      exact (edist_pos.2 (Ne.symm hne)).ne'
  -- a bi-infinite leaf through `P (G u)`
  push Not at hcrit
  obtain ⟨u, hu, huE⟩ := hcrit
  obtain ⟨c, hc, hc0⟩ : ∃ c : C(ℝ, X), s26v_IsTraj q c ∧ c 0 = P (G u) := not_not.1 huE
  have huV : G u ∈ V := hbefore u hu
  let c' : C(ℝ, R) := ⟨fun t => ⟨c t, hcR c hc t⟩, c.continuous.subtype_mk _⟩
  obtain ⟨C, ⟨hC0, hCl⟩, -⟩ := cov.existsUnique_continuousMap_lifts c' 0 ⟨G u, huV⟩
    (Subtype.ext (by show π _ = c 0; rw [hP]; exact hc0.symm))
  have hCl' : π ∘ C = c := funext fun t => congrArg Subtype.val (congrFun hCl t)
  have hflat : ∀ r (hr : r ∈ Ico u t), ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc u r) ∧ θ u = 0 ∧
      ∀ v ∈ Icc u r, c (θ v) = (P ∘ G) v := fun r hr =>
    leaf_lift_Icc hq hr.1 (hηc u r (hsub u r hu.1 hr.2)) (hleaf' u r hr.1 hu.1 hr.2) (c := c)
      hc hc0
  choose θ hθc hθu hθ using hflat
  have hid : ∀ r (hr : r ∈ Ico u t), ∀ v (hv : v ∈ Icc u r), (C (θ r hr v) : Y) = G v := by
    intro r hr v hv
    have := eq_lift_of_flat cov hr.1 hG.continuousOn (hsub u r hu.1 hr.2) C hCl (hθc r hr)
      (by rw [hθu r hr]; exact hC0) (fun x hx => Subtype.ext (by
        show π _ = c (θ r hr x); rw [hP]; exact (hθ r hr x hx).symm)) v hv
    exact congrArg Subtype.val this
  by_cases hbd : ∃ A B : ℝ, ∀ r (hr : r ∈ Ico u t), ∀ v ∈ Icc u r, θ r hr v ∈ Icc A B
  · -- bounded flat times: the endpoint would lie in `V`
    exfalso
    obtain ⟨A, B, hAB⟩ := hbd
    obtain ⟨y, hy, -⟩ := exists_lift_of_bounded (θ₀ := 0) (a := A) (b := B) cov hu.2
      hG.continuousOn (fun r hr => hbefore r ⟨hu.1.trans hr.1, hr.2⟩) c'.continuous
      fun r hr => ⟨θ r hr, hθc r hr, hθu r hr, fun v hv =>
        ⟨Subtype.ext (by show π _ = c (θ r hr v); rw [hP]; exact (hθ r hr v hv).symm),
          hAB r hr v hv⟩⟩
    apply hGt
    rw [← hy]
    exact y.2
  -- unbounded flat times: infinite cost
  obtain ⟨T, hT, hT0, κ, hκ, hκj⟩ := hcost c C hc hCl'
  push Not at hbd
  by_cases hup : ∀ M : ℝ, ∃ r, ∃ (hr : r ∈ Ico u t), ∃ v ∈ Icc u r, M ≤ θ r hr v
  · refine wLength_eq_top_of_unbounded_family w γ (fun x => (C x : Y)) hT hκ
      (fun j => (hκj j).1) fun N => ?_
    obtain ⟨r, hr, v, hv, hM⟩ := hup (T N)
    refine ⟨u, v, h0a.trans hu.1, hv.1, (hv.2.trans hr.2.le).trans ht1, θ r hr,
      (hθc r hr).mono (Icc_subset_Icc_right hv.2), fun x hx => ?_,
      by rw [hθu r hr]; exact hT0, hM⟩
    show γ x = (C (θ r hr x) : Y)
    rw [← hGx, hid r hr x ⟨hx.1, hx.2.trans hv.2⟩]
  · push Not at hup
    obtain ⟨M, hM⟩ := hup
    refine wLength_eq_top_of_unbounded_family w γ (fun x => (C (-x) : Y)) hT hκ
      (fun j => (hκj j).2) fun N => ?_
    obtain ⟨r, hr, v, hv, hnot⟩ := hbd (-T N) M
    have hlt : θ r hr v < -T N := by
      by_contra hge
      push Not at hge
      exact hnot ⟨hge, (hM r hr v hv).le⟩
    refine ⟨u, v, h0a.trans hu.1, hv.1, (hv.2.trans hr.2.le).trans ht1, fun x => -θ r hr x,
      ((hθc r hr).mono (Icc_subset_Icc_right hv.2)).neg, fun x hx => ?_, ?_, ?_⟩
    · show γ x = (C (- -θ r hr x) : Y)
      rw [neg_neg, ← hGx, hid r hr x ⟨hx.1, hx.2.trans hv.2⟩]
    · show -θ r hr u ≤ T 0
      rw [hθu r hr, neg_zero]
      exact hT0
    · show T N ≤ -θ r hr v
      linarith


/-- **Lifting trajectories through a local biholomorphism** (bridge for `hcost`): if `p ∘ ch` is a
unit-speed horizontal trajectory of `q` at `t`, `ch` is continuous at `t`, the local expression of `p`
is analytic at the chart point, `qh = (q ∘ P) · P'²` near it, and `qh` does not vanish there, then
`ch` is a unit-speed horizontal trajectory of `qh` at `t` (local inverse function theorem). -/
theorem s26v_trajAt_lift {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace X'] [ChartedSpace ℂ X'] {qh : X' → ℂ → ℂ} {q : X → ℂ → ℂ} {p : X' → X}
    {ch : ℝ → X'} {t : ℝ} (hc : s26v_IsTrajAt q (p ∘ ch) t) (hcont : ContinuousAt ch t)
    (hP : AnalyticAt ℂ (trajChartExpr p (ch t)) (chartAt ℂ (ch t) (ch t)))
    (hrel : ∀ᶠ z in 𝓝 (chartAt ℂ (ch t) (ch t)),
      qh (ch t) z = q (p (ch t)) (trajChartExpr p (ch t) z) *
        deriv (trajChartExpr p (ch t)) z ^ 2)
    (hreg : qh (ch t) (chartAt ℂ (ch t) (ch t)) ≠ 0) : s26v_IsTrajAt qh ch t := by
  obtain ⟨-, v, hv, hqv⟩ := hc
  set y := ch t with hy
  set κ := chartAt ℂ y with hκ
  set P := trajChartExpr p y with hPdef
  set z₀ := κ y with hz₀
  have h1 := hrel.self_of_nhds
  have hPz : P z₀ = chartAt ℂ (p y) (p y) := by
    show chartAt ℂ (p y) (p (κ.symm (κ y))) = _
    rw [κ.left_inv (mem_chart_source ℂ y)]
  have hP' : deriv P z₀ ≠ 0 := by
    intro h
    apply hreg
    rw [h1, h]
    ring
  have hs : HasStrictDerivAt P (deriv P z₀) z₀ := hP.hasStrictDerivAt
  have hQ := hs.to_localInverse hP'
  have hleft := hs.eventually_left_inverse hP'
  set Q := hs.localInverse P (deriv P z₀) z₀ hP' with hQdef
  have hgt : Tendsto (fun s => κ (ch s)) (𝓝 t) (𝓝 z₀) :=
    (κ.continuousAt (mem_chart_source ℂ y)).comp hcont
  have hev : (fun s => κ (ch s)) =ᶠ[𝓝 t] Q ∘ (fun s => chartAt ℂ (p y) (p (ch s))) := by
    filter_upwards [hgt.eventually hleft,
      hcont.preimage_mem_nhds (κ.open_source.mem_nhds (mem_chart_source ℂ y))] with s hs1 hs2
    have : P (κ (ch s)) = chartAt ℂ (p y) (p (ch s)) := by
      show chartAt ℂ (p y) (p (κ.symm (κ (ch s)))) = _
      rw [κ.left_inv hs2]
    show κ (ch s) = Q (chartAt ℂ (p y) (p (ch s)))
    rw [← this, hs1]
  refine ⟨hcont, (deriv P z₀)⁻¹ * v, ?_, ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hQ' : HasDerivAt Q (deriv P z₀)⁻¹ (chartAt ℂ (p y) (p y)) := by
      rw [← hPz]
      exact hQ.hasDerivAt
    exact hQ'.comp t hv
  · show qh y z₀ * ((deriv P z₀)⁻¹ * v) ^ 2 = 1
    rw [h1, hPz]
    have hp2 : deriv P z₀ ^ 2 ≠ 0 := pow_ne_zero 2 hP'
    calc _ = q (p y) (chartAt ℂ (p y) (p y)) * v ^ 2 * (deriv P z₀ ^ 2 * (deriv P z₀ ^ 2)⁻¹) := by
          ring
      _ = 1 := by
          rw [mul_inv_cancel₀ hp2, mul_one]
          exact hqv

/-- **Dyadic trajectory costs, explicit form**: for `|s₀| + 2 < 2^m`, if the trajectory `C` stays in
`W j` for `|t - s₀| < 2^{j+1}`, the weight on `W j` is `≥ c 2^{-j} Q`, and the local cost estimate
holds (`bg_traj_cost_local`: weight `≥ λ Q` on `[a, b]` costs `λ c₀ (b - a) / 4`), then the interval
`[|s₀| + 2^j, |s₀| + 2^{j+1}]` costs at least `c c₀ 2^{-m} / 4`. -/
theorem dyadic_cost_le {Y : Type*} [PseudoMetricSpace Y] {w : Y → ℝ≥0∞} {C : ℝ → Y}
    {s₀ c₀ : ℝ} (hc₀ : 0 < c₀) {Q : Y → ℝ} (hQ : ∀ t, 0 < Q (C t)) {W : ℕ → Set Y}
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hW : ∀ j, ∀ t ∈ Ioo (s₀ - 2 ^ (j + 1)) (s₀ + 2 ^ (j + 1)), C t ∈ W j)
    (hwW : ∀ j, ∀ p ∈ W j, c * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * Q p) ≤ w p)
    (hloc : ∀ lam a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, 0 < lam * Q (C t)) →
      (∀ t ∈ Icc a b, ENNReal.ofReal (lam * Q (C t)) ≤ w (C t)) →
      ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w C (Icc a b))
    {m : ℕ} (hm : |s₀| + 2 < 2 ^ m) (j : ℕ) :
    ENNReal.ofReal (c.toReal * c₀ * ((2 : ℝ) ^ m)⁻¹) / 4 ≤
      wVarOn w C (Icc (|s₀| + 2 ^ j) (|s₀| + 2 ^ (j + 1))) := by
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc hct
  set k := j + m
  set lam := c.toReal * ((2 : ℝ) ^ k)⁻¹ with hlam
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hk : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ m * 2 ^ j := by
    rw [show k + 1 = (m + j) + 1 by omega, pow_succ, pow_add]; ring
  have hsub : ∀ t ∈ Icc (|s₀| + 2 ^ j) (|s₀| + 2 ^ (j + 1)), C t ∈ W k := fun t ht =>
    hW k t ⟨by
      have := le_abs_self s₀
      have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      linarith [ht.1], by
      have h1 := neg_abs_le s₀
      have h2 : (|s₀| + 2) * 2 ^ j ≤ 2 ^ m * 2 ^ j := by gcongr
      have h3 : |s₀| ≤ |s₀| * 2 ^ j := le_mul_of_one_le_right (abs_nonneg _) h2j
      rw [pow_succ] at ht
      rw [hk]
      nlinarith [ht.2]⟩
  have hle : (|s₀| + 2 ^ j) ≤ |s₀| + 2 ^ (j + 1) := by
    gcongr
    · norm_num
    · omega
  have hlampos : 0 < lam := mul_pos hcr (by positivity)
  have hcost := hloc lam _ _ hle (fun t _ => mul_pos hlampos (hQ _)) fun t ht => by
    refine le_trans (le_of_eq ?_) (hwW k _ (hsub t ht))
    rw [hlam, mul_assoc, ENNReal.ofReal_mul hcr.le, ENNReal.ofReal_toReal hct]
  refine le_trans (le_of_eq ?_) hcost
  rw [show |s₀| + 2 ^ (j + 1) - (|s₀| + 2 ^ j) = (2 : ℝ) ^ j by rw [pow_succ]; ring,
    div_eq_mul_inv, div_eq_mul_inv, mul_right_comm (ENNReal.ofReal (lam * c₀)),
    ← ENNReal.ofReal_mul (mul_pos hlampos hc₀).le]
  congr 2
  rw [hlam, show k = j + m from rfl, pow_add]
  field_simp

/-- **Dyadic trajectory costs** (input `hcost` of `wLength_eq_top_case_e`), existential form of
`dyadic_cost_le`. -/
theorem exists_dyadic_cost {Y : Type*} [PseudoMetricSpace Y] {w : Y → ℝ≥0∞} {C : ℝ → Y}
    {s₀ c₀ : ℝ} (hc₀ : 0 < c₀) {Q : Y → ℝ} (hQ : ∀ t, 0 < Q (C t)) {W : ℕ → Set Y}
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hW : ∀ j, ∀ t ∈ Ioo (s₀ - 2 ^ (j + 1)) (s₀ + 2 ^ (j + 1)), C t ∈ W j)
    (hwW : ∀ j, ∀ p ∈ W j, c * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * Q p) ≤ w p)
    (hloc : ∀ lam a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, 0 < lam * Q (C t)) →
      (∀ t ∈ Icc a b, ENNReal.ofReal (lam * Q (C t)) ≤ w (C t)) →
      ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w C (Icc a b)) :
    ∃ T : ℕ → ℝ, Monotone T ∧ 0 ≤ T 0 ∧ ∃ κ : ℝ≥0∞, κ ≠ 0 ∧
      ∀ j, κ ≤ wVarOn w C (Icc (T j) (T (j + 1))) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|s₀| + 2) (by norm_num : (1 : ℝ) < 2)
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc hct
  refine ⟨fun j => |s₀| + 2 ^ j, fun i j hij => ?_, by positivity,
    ENNReal.ofReal (c.toReal * c₀ * ((2 : ℝ) ^ m)⁻¹) / 4, ?_,
    dyadic_cost_le hc₀ hQ hc hct hW hwW hloc hm⟩
  · simp only
    gcongr
    norm_num
  · exact ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', by norm_num⟩
end Thurston
