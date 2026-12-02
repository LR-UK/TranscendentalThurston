module

public import Thurston.Cylinder.CaseECost
public import Thurston.Cylinder.TrajReach
public import Thurston.Cylinder.LeafLimit
public import Thurston.Analysis.ShortCompact

@[expose] public section

/-! # No short loops: compactness and the trichotomy (steps (L-c), (L-d))

A sequence of loops of bounded weighted length (weight `≥ c > 0`, lower semicontinuous) has
reparametrisations converging (after a subsequence) to a loop `γ`. If the loops have transverse
oscillation `δ_n → 0` in every flow box of `q` (through `G`), then on every subinterval inside the
covering locus `Vc` the projection of `γ` is a leaf path (`im_eq_of_tendsto`,
`isLeafPath_of_im_const`), so a limit meeting `Vc` and its complement has infinite length (case (e),
`wLength_eq_top_case_e_flow`), contradicting the length bound. With the cases "entirely outside
`Vc`" (f) and "entirely inside `Vc`" (g) excluded by hypothesis, there is no such sequence.

* `im_bound_of_comp`: transverse bounds pass to monotone surjective reparametrisations.
* `loop_of_comp`, `false_of_short_loops`.
* `limit_not_outside`: case (f) from a large weight near `Vcᶜ` and a uniform chord bound.
* `exists_chord_Icc`: circle chords give interval chords (`u = 0`).
-/

open Set Filter Topology LiZhongQC Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- Transverse bounds pass from `g` to `g'` when `g = g' ∘ Φ` with `Φ` monotone and surjective. -/
theorem im_bound_of_comp {Y : Type*} [TopologicalSpace Y] {W : Set Y} {Zc : Y → ℂ} {δ : ℝ}
    {g g' : C(Icc (0 : ℝ) 1, Y)} {Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)} (hΦm : Monotone Φ)
    (hΦs : Function.Surjective Φ) (hcomp : g'.comp Φ = g)
    (hb : ∀ a b : Icc (0 : ℝ) 1, a ≤ b → MapsTo g (Icc a b) W →
      |(Zc (g b)).im - (Zc (g a)).im| ≤ δ) :
    ∀ a b : Icc (0 : ℝ) 1, a ≤ b → MapsTo g' (Icc a b) W →
      |(Zc (g' b)).im - (Zc (g' a)).im| ≤ δ := by
  intro a b hab hm
  obtain ⟨θa, θb, hθ, ha, hb', hmid⟩ := exists_subarc_of_comp hΦm hΦs hcomp hab
  have := hb θa θb hθ fun θ hθ' => by
    obtain ⟨s, hs1, hs2, hs⟩ := hmid θ hθ'.1 hθ'.2
    rw [hs]
    exact hm ⟨hs1, hs2⟩
  rwa [ha, hb'] at this

/-- Monotone surjective reparametrisations of a loop on `[0, 1]` are loops. -/
theorem loop_of_comp {Y : Type*} [TopologicalSpace Y] {g g' : C(Icc (0 : ℝ) 1, Y)}
    {Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)} (hΦm : Monotone Φ) (hΦs : Function.Surjective Φ)
    (hcomp : g'.comp Φ = g)
    (hloop : g ⟨0, left_mem_Icc.2 zero_le_one⟩ = g ⟨1, right_mem_Icc.2 zero_le_one⟩) :
    g' ⟨0, left_mem_Icc.2 zero_le_one⟩ = g' ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  have h0 : Φ ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    obtain ⟨θ, hθ⟩ := hΦs ⟨0, left_mem_Icc.2 zero_le_one⟩
    apply le_antisymm
    · exact (hΦm (show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ≤ θ from θ.2.1)).trans
        hθ.le
    · exact (Φ _).2.1
  have h1 : Φ ⟨1, right_mem_Icc.2 zero_le_one⟩ = ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
    obtain ⟨θ, hθ⟩ := hΦs ⟨1, right_mem_Icc.2 zero_le_one⟩
    apply le_antisymm
    · exact (Φ _).2.2
    · exact hθ.symm.le.trans
        (hΦm (show θ ≤ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) from θ.2.2))
  have e0 : g ⟨0, left_mem_Icc.2 zero_le_one⟩ = g' ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
    rw [← hcomp, ContinuousMap.comp_apply, h0]
  have e1 : g ⟨1, right_mem_Icc.2 zero_le_one⟩ = g' ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
    rw [← hcomp, ContinuousMap.comp_apply, h1]
  rw [← e0, ← e1, hloop]

/-- **No short loops** (steps (L-c), (L-d)): a sequence of loops of bounded weighted length with
transverse oscillation `→ 0` in every flow box cannot exist once the limit cases "entirely outside
`Vc`" (f) and "entirely inside `Vc`" (g) are excluded (`hfg`); the mixed case (e) is
`wLength_eq_top_case_e_flow`. -/
theorem false_of_short_loops {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [IsManifold 𝓘(ℂ) ω X] [MetricSpace Y] [CompactSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y]
    [RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, ℂ) x)] [IsManifold 𝓘(ℝ, ℂ) 1 Y]
    [IsContinuousRiemannianBundle ℂ (fun x : Y => TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsRiemannianManifold 𝓘(ℝ, ℂ) Y]
    {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hcomp : ∀ (y : Y) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      c₀ * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖)
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {V : TopologicalSpace.Opens Y}
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {F : ℕ → ℂ → V} {r : ℕ → ℝ} {W : ℕ → ℕ → Set Y} {c : ℕ → ℝ≥0∞} {w : Y → ℝ≥0∞}
    (hnat : ∀ n, 0 < r n ∧ ∀ u ∈ rect (-r n) (r n) (-r n) (r n),
      s26v_a_IsNatAt (liftQDHol q (fun p : V => G p)) (F n) u)
    (hcov : ∀ p : V, liftQDHol q (fun p : V => G p) p (chartAt ℂ p p) ≠ 0 →
      ∃ n, p ∈ F n '' rect (-r n) (r n) (-r n) (r n))
    (hc : ∀ n, c n ≠ 0 ∧ c n ≤ 1)
    (hwW : ∀ n j, ∀ p ∈ W n j,
      c n * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ (liftQD q G) p) ≤ w p)
    (hwin : ∀ n j, ∀ y : ℝ, |y| < r n →
      F n (y * Complex.I) ∉ s26v_E (liftQDHol q (fun p : V => G p)) →
      ∀ γ : C(ℝ, V), s26v_IsTraj (liftQDHol q (fun p : V => G p)) γ →
      γ 0 = F n (y * Complex.I) →
      ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), (γ t : Y) ∈ W n j)
    {Vc : Set Y} (hVco : IsOpen Vc) {pr : Vc → X} {R : Set X} (hVR : ∀ v, pr v ∈ R)
    (cov : IsCoveringMap fun v => (⟨pr v, hVR v⟩ : R))
    (hcR : ∀ c : ℝ → X, (∀ t, s26v_IsTrajAt q c t) → ∀ t, c t ∈ R)
    (hπ : ∀ y (h : y ∈ Vc), pr ⟨y, h⟩ = G y) (hVc : Vc ⊆ V)
    (hinj : ∀ y ∈ Vc, ∃ U ∈ 𝓝 y, InjOn G U)
    (hreg : ∀ y ∈ Vc, q (G y) (chartAt ℂ (G y) (G y)) ≠ 0)
    {w' : Y → ℝ≥0∞} (hww' : ∀ y, w y ≤ w' y) (hwE : ∀ y ∈ Vc, G y ∈ s26v_E q → w' y = ⊤)
    (hw'l : LowerSemicontinuous w') {ε : ℝ≥0∞} (hε : ε ≠ 0) (hεw : ∀ y, ε ≤ w' y)
    {Lw : ℝ≥0∞} (hLw : Lw ≠ ⊤) (g : ℕ → C(Icc (0 : ℝ) 1, Y))
    (hgloop : ∀ n, g n ⟨0, left_mem_Icc.2 zero_le_one⟩ = g n ⟨1, right_mem_Icc.2 zero_le_one⟩)
    (hglen : ∀ n, wLength w' (g n) ≤ Lw)
    (hbox : ∀ y ∈ Vc, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧
      ∀ (B : Set X) (Z : X → ℂ), s26v_IsFlowBox q B Z → ∃ δ : ℕ → ℝ,
        Tendsto δ atTop (𝓝 0) ∧ ∀ n (a b : Icc (0 : ℝ) 1), a ≤ b →
          MapsTo (g n) (Icc a b) ((Vc ∩ G ⁻¹' B) ∩ O) →
          |(Z (G (g n b))).im - (Z (G (g n a))).im| ≤ δ n)
    (hfg : ∀ (γ : C(Icc (0 : ℝ) 1, Y)) (g' : ℕ → C(Icc (0 : ℝ) 1, Y)) (φ : ℕ → ℕ),
      StrictMono φ →
      (∀ n, ∃ Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1), Monotone Φ ∧ Function.Surjective Φ ∧
        (g' n).comp Φ = g n) →
      Tendsto (g' ∘ φ) atTop (𝓝 γ) →
      (∀ n, wLength w' (g' n) ≤ Lw) →
      γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨1, right_mem_Icc.2 zero_le_one⟩ →
      ((∀ a, γ a ∉ Vc) → False) ∧
      ((∀ a, γ a ∈ Vc) →
        IsLeafPath q (fun v => G (γ (projIcc 0 1 zero_le_one v))) → False)) : False := by
  obtain ⟨g', K, -, hg'len, hg'comp, γ, -, φ, hφ, hlim⟩ :=
    exists_tendsto_subseq_of_wLength_le hε hεw hLw g hglen
  have hg'loop : ∀ n, g' n ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      g' n ⟨1, right_mem_Icc.2 zero_le_one⟩ := fun n => by
    obtain ⟨Φ, hΦm, hΦs, hΦc⟩ := hg'comp n
    exact loop_of_comp hΦm hΦs hΦc (hgloop n)
  have hγloop : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
    have h0 := ((continuous_eval_const
      (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).tendsto γ).comp hlim
    have h1 := ((continuous_eval_const
      (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)).tendsto γ).comp hlim
    exact tendsto_nhds_unique h0 (h1.congr fun n => (hg'loop (φ n)).symm)
  have hGc : ContinuousOn G Vc := fun y hy =>
    (hG y (hVc hy)).continuousAt.continuousWithinAt
  have hleaf : ∀ s r (hsr : s ≤ r), 0 ≤ s → r ≤ 1 →
      (∀ v ∈ Icc s r, IccExtend zero_le_one γ v ∈ Vc) →
      IsLeafPath q (fun v => (G ∘ IccExtend zero_le_one γ) (projIcc s r hsr v)) := by
    intro s r hsr hs0 hr1 hsub
    refine isLeafPath_of_im_const hq hVco hGc hreg (γ := IccExtend zero_le_one γ)
      (γ.continuous.comp continuous_projIcc) hsr hsub ?_
    intro v₀ hv₀
    obtain ⟨O, hOo, hyO, hbO⟩ := hbox _ (hsub v₀ hv₀)
    refine ⟨O, hOo, hyO, fun B Z hB a b hsa hab hbr hmapB => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hbO B Z hB
    have hWo : IsOpen ((Vc ∩ G ⁻¹' B) ∩ O) := (hGc.isOpen_inter_preimage hVco hB.1).inter hOo
    have hZc : ContinuousOn (fun y => Z (G y)) ((Vc ∩ G ⁻¹' B) ∩ O) :=
      hB.2.1.comp (hGc.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    have hbound : ∀ n (a' b' : Icc (0 : ℝ) 1), a' ≤ b' →
        MapsTo ((g' ∘ φ) n) (Icc a' b') ((Vc ∩ G ⁻¹' B) ∩ O) →
        |((fun y => Z (G y)) ((g' ∘ φ) n b')).im -
          ((fun y => Z (G y)) ((g' ∘ φ) n a')).im| ≤ (δ ∘ φ) n := by
      intro n
      obtain ⟨Φ, hΦm, hΦs, hΦc⟩ := hg'comp (φ n)
      exact im_bound_of_comp (Zc := fun y => Z (G y)) hΦm hΦs hΦc (hδb (φ n))
    have hδφ : Tendsto (δ ∘ φ) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hsa, hab.trans (hbr.trans hr1)⟩
    have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans (hsa.trans hab), hbr.trans hr1⟩
    have hpa : projIcc 0 1 zero_le_one a = ⟨a, ha01⟩ := projIcc_of_mem _ ha01
    have hpb : projIcc 0 1 zero_le_one b = ⟨b, hb01⟩ := projIcc_of_mem _ hb01
    have hmap : MapsTo γ (Icc (⟨a, ha01⟩ : Icc (0 : ℝ) 1) ⟨b, hb01⟩) ((Vc ∩ G ⁻¹' B) ∩ O) := by
      intro x hx
      have hx' : (x : ℝ) ∈ Icc a b := ⟨hx.1, hx.2⟩
      have e : IccExtend zero_le_one γ x = γ x := IccExtend_val _ _ x
      obtain ⟨h1, h2⟩ := hmapB x hx'
      rw [e] at h1 h2
      refine ⟨⟨?_, h2⟩, h1⟩
      rw [← e]
      exact hsub x ⟨hsa.trans hx'.1, hx'.2.trans hbr⟩
    have := im_eq_of_tendsto hWo hZc hlim hδφ hbound (show (⟨a, ha01⟩ : Icc (0 : ℝ) 1) ≤ ⟨b, hb01⟩
      from hab) hmap
    show (Z (G (γ (projIcc 0 1 zero_le_one b)))).im = (Z (G (γ (projIcc 0 1 zero_le_one a)))).im
    rw [hpa, hpb]
    exact this
  obtain ⟨hf, hgg⟩ := hfg γ g' φ hφ hg'comp hlim
    (fun n => (hg'len n).trans (hglen n)) hγloop
  refine false_of_limit_trichotomy hw'l (l := atTop) (γs := g' ∘ φ) hlim hLw
    (Eventually.of_forall fun n => (hg'len (φ n)).trans (hglen (φ n))) ?_ hf ?_
  · exact wLength_eq_top_case_e_flow hψ hc₀ hcomp hq hG hnat hcov hc hwW hwin hVco hVR cov hcR
      hπ hVc hinj hww' hwE γ hγloop hleaf
  · intro hin
    apply hgg hin
    have h := hleaf 0 1 zero_le_one le_rfl le_rfl (fun v hv => hin (projIcc 0 1 zero_le_one v))
    convert h using 1
    funext v
    change G (γ (projIcc 0 1 zero_le_one v)) =
      G (IccExtend zero_le_one γ (projIcc 0 1 zero_le_one v : ℝ))
    rw [IccExtend_val]


/-- A nonconstant closed leaf loop with finite weighted length cannot project to a critical
leaf if the weight is infinite over the critical set. -/
theorem exists_trajectory_of_finite_wLength_leaf_loop
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [MetricSpace Y] {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {γ : C(Icc (0 : ℝ) 1, Y)}
    (hloop : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨1, right_mem_Icc.2 zero_le_one⟩)
    (hne : ∃ u v, γ u ≠ γ v)
    {w : Y → ℝ≥0∞} (hwE : ∀ t, G (γ t) ∈ s26v_E q → w (γ t) = ⊤)
    (hfin : wLength w γ ≠ ⊤) :
    let η : ℝ → X := fun r => G (γ (projIcc 0 1 zero_le_one r))
    Continuous η → IsLeafPath q η →
    ∃ c : C(ℝ, X), s26v_IsTraj q c ∧ c 0 = G (γ ⟨0, left_mem_Icc.2 zero_le_one⟩) := by
  intro η hηc hleaf
  by_contra h
  have hη0 : η 0 ∈ s26v_E q := by
    simpa only [η, projIcc_left, s26v_E, mem_setOf_eq] using h
  have hη1 : η 1 ∈ s26v_E q := by
    have he : η 1 = η 0 := by
      dsimp [η]
      rw [projIcc_right, projIcc_left, hloop]
    exact he.symm ▸ hη0
  have htop (t : Icc (0 : ℝ) 1) : w (γ t) = ⊤ := by
    have hηt := mem_s26v_E_of_leaf hq t.2.2 hηc.continuousOn
      (hleaf.comp (continuous_subtype_val.comp continuous_projIcc)) (right_mem_Icc.2 t.2.2) hη1
    apply hwE t
    change η (t : ℝ) ∈ s26v_E q at hηt
    simpa only [η, projIcc_val] using hηt
  obtain ⟨u, v, huv⟩ := hne
  rcases le_total u v with huv' | hvu
  · exact hfin (wLength_eq_top_of_top w γ huv' (fun t _ => htop t) (fun he => huv (edist_eq_zero.mp he)))
  · exact hfin (wLength_eq_top_of_top w γ hvu (fun t _ => htop t) (fun he => huv.symm (edist_eq_zero.mp he)))

/-- **Case (f)**: if the weight is `≥ N` on an open `O ⊇ Vcᶜ`, every loop has a chord of length
`≥ s`, and `Lw < N s`, then a limit of reparametrised short loops cannot lie entirely outside `Vc`. -/
theorem limit_not_outside {Y : Type*} [MetricSpace Y] {Vc O : Set Y} (hO : IsOpen O)
    (hVO : Vcᶜ ⊆ O) {w : Y → ℝ≥0∞} {N s Lw : ℝ≥0∞} (hNw : ∀ y ∈ O, N ≤ w y) (hNs : Lw < N * s)
    {g : ℕ → C(Icc (0 : ℝ) 1, Y)}
    (hchord : ∀ n, ∃ u v : Icc (0 : ℝ) 1, u ≤ v ∧ s ≤ edist (g n u) (g n v))
    {γ : C(Icc (0 : ℝ) 1, Y)} {g' : ℕ → C(Icc (0 : ℝ) 1, Y)} {φ : ℕ → ℕ}
    (hcomp : ∀ n, ∃ Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1), Monotone Φ ∧ Function.Surjective Φ ∧
      (g' n).comp Φ = g n)
    (hlim : Tendsto (g' ∘ φ) atTop (𝓝 γ)) (hlen : ∀ n, wLength w (g' n) ≤ Lw)
    (hout : ∀ a, γ a ∉ Vc) : False := by
  have hch' : ∀ n, ∃ u v : Icc (0 : ℝ) 1, u ≤ v ∧ s ≤ edist ((g' ∘ φ) n u) ((g' ∘ φ) n v) := by
    intro n
    obtain ⟨Φ, hΦm, -, hΦc⟩ := hcomp (φ n)
    obtain ⟨u, v, huv, hs⟩ := hchord (φ n)
    refine ⟨Φ u, Φ v, hΦm huv, ?_⟩
    have e : ∀ θ, g (φ n) θ = g' (φ n) (Φ θ) := fun θ => by rw [← hΦc]; rfl
    rw [e, e] at hs
    exact hs
  obtain ⟨n, hn⟩ := (eventually_le_wLength_of_mapsTo hO hNw hlim (fun a => hVO (hout a))
    hch').exists
  exact absurd (hn.trans (hlen (φ n))) (not_le.2 hNs)

/-- **From a circle chord to an interval chord** (ANSWER Q0015): if `g` on `[0, 1]` has the same
range as a loop `Γ` and starts at `Γ t₀`, a point of `Γ` at distance `≥ s` from `Γ t₀` gives the
ordered chord `u = 0 ≤ v` of `limit_not_outside`. -/
theorem exists_chord_Icc {X : Type*} [PseudoMetricSpace X] {Γ : C(Circle, X)} {t₀ t : Circle}
    {s : ℝ} (hs : s ≤ dist (Γ t) (Γ t₀)) {g : C(Icc (0 : ℝ) 1, X)} (hrange : range g = range Γ)
    (h0 : g ⟨0, left_mem_Icc.2 zero_le_one⟩ = Γ t₀) :
    ∃ u v : Icc (0 : ℝ) 1, u ≤ v ∧ ENNReal.ofReal s ≤ edist (g u) (g v) := by
  obtain ⟨v, hv⟩ : Γ t ∈ range g := by rw [hrange]; exact mem_range_self t
  refine ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, v, v.2.1, ?_⟩
  rw [h0, hv, edist_dist, dist_comm]
  exact ENNReal.ofReal_le_ofReal hs
end Thurston
