module

public import Thurston.Cylinder.CaseE
public import Thurston.Cylinder.TrajReach
public import Thurston.Cylinder.FlowLift
public import Thurston.Cylinder.TrajectoryCostSurface
public import Thurston.Cylinder.LiftWeight
public import Thurston.Teichmuller.RestrictQD
public import Thurston.Cylinder.VIdentity

@[expose] public section

/-! # The trajectory costs of case (e) from the dyadic weight

The input `hcost` of `wLength_eq_top_case_e`, for the data of `exists_flowDensity_lift`: a
bi-infinite trajectory `γ` of the lifted differential on the regular locus `V` meets a natural
rectangle `F n (rect)`, hence passes through the transversal point `F n (y I)`
(`exists_time_of_traj_segment'`) at a time `τ`; the windows `W n j` contain `γ` for
`|t - τ| < 2^{j+1}`; the local cost estimate (`traj_wVarOn_ge_of_cont`) and `dyadic_cost_le` give
the same costs `κ` on `[|τ| + 2^j, |τ| + 2^{j+1}]` in both time directions.

* `liftQDHol_val_eq`, `s26v_trajAt_val_liftQDHol`, `s26v_trajAt_liftQDHol_of_val`: trajectories on `V`
  are trajectories in `Y` and conversely.
* `s26v_trajAt_liftQD_of_comp`: covering lifts of downstairs trajectories are trajectories upstairs.
* `traj_cost_of_flowDensity`, `hcost_of_flowDensity` (the input `hcost` of case (e)).
* `liftQD_ne_zero_of_injOn`: the lift does not vanish over regular points where `G` is locally injective.
* `wLength_eq_top_case_e_flow`: case (e) with the flow-density weight.
-/

open Set Filter Topology LiZhongQC Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

section Bridge

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The lifted differential on an open subset agrees at chart points with the lift on `Y`. -/
theorem liftQDHol_val_eq {q : X → ℂ → ℂ} {G : Y → X} {V : TopologicalSpace.Opens Y} (p : V) :
    liftQDHol q (fun p : V => G p) p (chartAt ℂ p p) =
      liftQD q G (p : Y) (chartAt ℂ (p : Y) (p : Y)) := by
  have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := mem_chart_target ℂ p
  rw [liftQDHol_eq hz]
  show liftQD q (fun p : V => G p) p (chartAt ℂ p p) = liftQD q G (p : Y) (chartAt ℂ p p)
  have hder : deriv (fun z' => chartAt ℂ (G ((chartAt ℂ (p : Y)).symm (chartAt ℂ p p)))
        (G ((chartAt ℂ p).symm z' : Y))) (chartAt ℂ p p) =
      deriv (fun z' => chartAt ℂ (G ((chartAt ℂ (p : Y)).symm (chartAt ℂ p p)))
        (G ((chartAt ℂ (p : Y)).symm z'))) (chartAt ℂ p p) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with z hz'
    rw [chart_subtype_symm_val p hz']
  unfold liftQD
  dsimp only
  rw [chart_subtype_symm_val p hz, hder]

/-- **Trajectories on `V` are trajectories in `Y`** (of the lift `liftQD q G`). -/
theorem s26v_trajAt_val_liftQDHol {q : X → ℂ → ℂ} {G : Y → X} {V : TopologicalSpace.Opens Y}
    {γ : ℝ → V} {t : ℝ} (h : s26v_IsTrajAt (liftQDHol q (fun p : V => G p)) γ t) :
    s26v_IsTrajAt (liftQD q G) (fun s => (γ s : Y)) t := by
  obtain ⟨hc, v, hv, hq⟩ := h
  refine ⟨continuous_subtype_val.continuousAt.comp hc, v, hv, ?_⟩
  rw [liftQDHol_val_eq] at hq
  exact hq


/-- **Covering lifts of downstairs trajectories are trajectories of the lifted differential**: if
`G ∘ ch` is a unit-speed horizontal trajectory of `q` at `t`, `ch` is continuous at `t`, `G` is
holomorphic near `ch t` and the lift does not vanish there, then `ch` is a trajectory of
`liftQD q G` at `t`. -/
theorem s26v_trajAt_liftQD_of_comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {ch : ℝ → Y} {t : ℝ}
    (hc : s26v_IsTrajAt q (G ∘ ch) t) (hcont : ContinuousAt ch t)
    (hG : ∀ᶠ y in 𝓝 (ch t), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hreg : liftQD q G (ch t) (chartAt ℂ (ch t) (ch t)) ≠ 0) :
    s26v_IsTrajAt (liftQD q G) ch t := by
  set y := ch t with hy
  set κ := chartAt ℂ y with hκ
  have hy0 : y ∈ κ.source := mem_chart_source ℂ y
  have hGc : ContinuousAt G y := hG.self_of_nhds.continuousAt
  have hsymm : Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
    have := κ.continuousAt_symm (κ.map_source hy0)
    rw [ContinuousAt, κ.left_inv hy0] at this
    exact this
  have hev : ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (κ.symm z) ∧
      G (κ.symm z) ∈ (chartAt ℂ (G y)).source :=
    Filter.Eventually.and (show ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target from
      κ.open_target.mem_nhds (κ.map_source hy0)) ((hsymm.eventually hG).and
      (hsymm.eventually (hGc.preimage_mem_nhds
        ((chartAt ℂ (G y)).open_source.mem_nhds (mem_chart_source ℂ (G y))))))
  refine s26v_trajAt_lift hc hcont ?_ ?_ hreg
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with z hz
    exact differentiableAt_chartExpr (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas (G y)) ⟨hz.1, hz.2.2⟩ hz.2.1
  · filter_upwards [hev] with z hz
    exact liftQD_eq_target_chart hq hz.1 hz.2.1 hz.2.2

/-- Converse of `s26v_trajAt_val_liftQDHol`: a trajectory in `Y` of `liftQD q G` with values in
`V` is a trajectory on `V` of the lifted differential. -/
theorem s26v_trajAt_liftQDHol_of_val {q : X → ℂ → ℂ} {G : Y → X}
    {V : TopologicalSpace.Opens Y} {γ : ℝ → V} {t : ℝ}
    (h : s26v_IsTrajAt (liftQD q G) (fun s => (γ s : Y)) t) :
    s26v_IsTrajAt (liftQDHol q (fun p : V => G p)) γ t := by
  obtain ⟨hc, v, hv, hq⟩ := h
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc, v, hv, ?_⟩
  rw [liftQDHol_val_eq]
  exact hq
end Bridge

/-- **The trajectory costs of case (e)** (`hcost`), from the data of `exists_flowDensity_lift` and
the local comparison `hcomp` of the background metric. -/
theorem traj_cost_of_flowDensity {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [MetricSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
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
    (γ : C(ℝ, V)) (hγ : s26v_IsTraj (liftQDHol q (fun p : V => G p)) γ) :
    ∃ T : ℕ → ℝ, Monotone T ∧ 0 ≤ T 0 ∧ ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ ∀ j,
      κ ≤ wVarOn w (fun x => (γ x : Y)) (Icc (T j) (T (j + 1))) ∧
      κ ≤ wVarOn w (fun x => (γ (-x) : Y)) (Icc (T j) (T (j + 1))) := by
  classical
  set qV := liftQDHol q (fun p : V => G p) with hqVdef
  have hGV : ∀ p : V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun p : V => G p) p := fun p =>
    (hG p p.2).comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hqV : IsHolQuadDiff qV := isHolQuadDiff_liftQDHol hq hGV
  have hreg : ∀ t, qV (γ t) (chartAt ℂ (γ t) (γ t)) ≠ 0 := fun t h => by
    obtain ⟨-, v, -, hqv⟩ := hγ t
    rw [h, zero_mul] at hqv
    exact zero_ne_one hqv
  -- the transversal through `γ 0`
  obtain ⟨n, u, hu, hFu⟩ := hcov (γ 0) (hreg 0)
  obtain ⟨hr, hnatn⟩ := hnat n
  set ℓ : ℝ → V := fun s => F n ((u.im : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * (s : ℂ)) with hℓ
  have hmem : ∀ s ∈ uIcc u.re 0,
      ((u.im : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * (s : ℂ)) ∈ rect (-r n) (r n) (-r n) (r n) := by
    intro s hs
    have hre : ((u.im : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * (s : ℂ)).re = s := by simp
    have him : ((u.im : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * (s : ℂ)).im = u.im := by simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      obtain ⟨h1, h2⟩ := hu.1
      rcases mem_uIcc.1 hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [him]
      exact hu.2
  have hℓtraj : ∀ s ∈ uIcc u.re 0, ∀ᶠ s' in 𝓝 s, s26v_IsTrajAt qV ℓ s' := by
    intro s hs
    have ho : IsOpen {s' : ℝ |
        ((u.im : ℂ) * Complex.I + ((1 : ℝ) : ℂ) * (s' : ℂ)) ∈ rect (-r n) (r n) (-r n) (r n)} :=
      (isOpen_rect _ _ _ _).preimage (by fun_prop)
    filter_upwards [ho.mem_nhds (hmem s hs)] with s' hs'
    exact s26v_a_trajAt_of_natAt (Or.inl rfl) (hnatn _ hs')
  have h0 : γ 0 = ℓ u.re := by
    rw [← hFu]
    show F n u = F n _
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨τ, hτ⟩ := exists_time_of_traj_segment' hqV (c := γ) (fun t => hγ t) hℓtraj
    (t₀ := 0) h0
  have hτ' : γ τ = F n ((u.im : ℂ) * Complex.I) := by
    rw [hτ]
    show F n _ = F n _
    congr 1
    simp
  let γ' : C(ℝ, V) := ⟨fun s => γ (s + τ), by fun_prop⟩
  have hγ' : s26v_IsTraj qV γ' := fun s => s26v_trajAt_shift (hγ (s + τ))
  have hγ'0 : γ' 0 = F n ((u.im : ℂ) * Complex.I) := by
    show γ (0 + τ) = _
    rw [zero_add, hτ']
  have hnotE : F n ((u.im : ℂ) * Complex.I) ∉ s26v_E qV := fun hE => hE ⟨γ', hγ', hγ'0⟩
  have hyr : |u.im| < r n := abs_lt.2 hu.2
  have hwin' : ∀ j, ∀ t ∈ Ioo (τ - 2 ^ (j + 1)) (τ + 2 ^ (j + 1)), (γ t : Y) ∈ W n j := by
    intro j t ht
    have := hwin n j u.im hyr hnotE γ' hγ' hγ'0 (t - τ)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e : γ' (t - τ) = γ t := by
      show γ (t - τ + τ) = γ t
      rw [sub_add_cancel]
    rw [e] at this
    exact this
  -- trajectories in `Y`, positivity and continuity of the ratio
  have htrajY : ∀ t, s26v_IsTrajAt (liftQD q G) (fun s => (γ s : Y)) t := fun t =>
    s26v_trajAt_val_liftQDHol (hγ t)
  have hQpos : ∀ t, 0 < qRatio ψ (liftQD q G) (γ t : Y) := fun t => by
    have hne : liftQD q G (γ t : Y) (chartAt ℂ (γ t : Y) (γ t : Y)) ≠ 0 := by
      rw [← liftQDHol_val_eq]
      exact hreg t
    exact div_pos (Real.sqrt_pos.2 (norm_pos_iff.2 hne))
      (bgCoeff_pos hψ _ (mem_chart_target ℂ _))
  have hQc : ∀ t, ContinuousAt (qRatio ψ (liftQD q G)) (γ t : Y) := fun t =>
    continuousAt_qRatio_liftQD hψ hq (by
      filter_upwards [V.isOpen.mem_nhds (γ t).2] with p hp
      exact hG p hp)
  have hcn := hc n
  have hct : c n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hcn.2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|τ| + 2) (by norm_num : (1 : ℝ) < 2)
  have hcr : 0 < (c n).toReal := ENNReal.toReal_pos hcn.1 hct
  refine ⟨fun j => |τ| + 2 ^ j, fun i j hij => ?_, by positivity,
    ENNReal.ofReal ((c n).toReal * c₀ * ((2 : ℝ) ^ m)⁻¹) / 4,
    ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', by norm_num⟩,
    fun j => ⟨?_, ?_⟩⟩
  · simp only
    gcongr
    norm_num
  · exact dyadic_cost_le (C := fun s => (γ s : Y)) (s₀ := τ) hc₀ hQpos hcn.1 hct hwin'
      (hwW n) (fun lam a b hab hpos hw => traj_wVarOn_ge_of_cont hψ hcomp hab
        (fun t _ => htrajY t) (fun t _ => hQc t) hpos hw) hm j
  · have hm' : |-τ| + 2 < 2 ^ m := by rwa [abs_neg]
    have := dyadic_cost_le (C := fun s => (γ (-s) : Y)) (s₀ := -τ) hc₀ (fun t => hQpos (-t))
      hcn.1 hct (fun j t ht => hwin' j (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (hwW n) (fun lam a b hab hpos hw => traj_wVarOn_ge_of_cont hψ hcomp hab
        (fun t _ => s26v_trajAt_neg (htrajY (-t))) (fun t _ => hQc (-t)) hpos hw) hm' j
    rw [abs_neg] at this
    exact this


/-- **The input `hcost` of `wLength_eq_top_case_e`** for covering lifts: a covering `π : Vc → X`
agreeing with `G`, on a subset `Vc` of the regular locus `V` where the lift does not vanish, and any
weight `w' ≥ w` (e.g. the weight of `exists_aux_density`, which is `⊤` on the lifted critical set). -/
theorem hcost_of_flowDensity {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [MetricSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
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
    {Vc : Set Y} {pr : Vc → X} (hπ : ∀ y (h : y ∈ Vc), pr ⟨y, h⟩ = G y) (hVc : Vc ⊆ V)
    (hreg : ∀ y ∈ Vc, q (G y) (chartAt ℂ (G y) (G y)) ≠ 0 → liftQD q G y (chartAt ℂ y y) ≠ 0)
    {w' : Y → ℝ≥0∞}
    (hww' : ∀ y, w y ≤ w' y) :
    ∀ (c' : ℝ → X) (C : C(ℝ, Vc)), (∀ t, s26v_IsTrajAt q c' t) → pr ∘ C = c' →
      ∃ T : ℕ → ℝ, Monotone T ∧ 0 ≤ T 0 ∧ ∃ κ : ℝ≥0∞, κ ≠ 0 ∧
        ∀ j, κ ≤ wVarOn w' (fun x => (C x : Y)) (Icc (T j) (T (j + 1))) ∧
          κ ≤ wVarOn w' (fun x => (C (-x) : Y)) (Icc (T j) (T (j + 1))) := by
  intro c' C hc' hCl
  have hCc : Continuous fun s => (C s : Y) := continuous_subtype_val.comp C.continuous
  let γ : C(ℝ, V) := ⟨fun s => ⟨(C s : Y), hVc (C s).2⟩, hCc.subtype_mk _⟩
  have hGC : (G ∘ fun s => (C s : Y)) = c' := funext fun s => by
    rw [Function.comp_apply, ← hπ _ (C s).2]
    exact congrFun hCl s
  have hγ : s26v_IsTraj (liftQDHol q (fun p : V => G p)) γ := fun t => by
    refine s26v_trajAt_liftQDHol_of_val (γ := γ) ?_
    have hq0 : q (G (C t)) (chartAt ℂ (G (C t)) (G (C t))) ≠ 0 := by
      obtain ⟨-, v, -, hqv⟩ := hc' t
      have e : c' t = G (C t) := by rw [← hGC]; rfl
      rw [e] at hqv
      intro h
      rw [h, zero_mul] at hqv
      exact zero_ne_one hqv
    refine s26v_trajAt_liftQD_of_comp hq ?_ hCc.continuousAt ?_ (hreg _ (C t).2 hq0)
    · show s26v_IsTrajAt q (G ∘ fun s => (C s : Y)) t
      rw [hGC]
      exact hc' t
    · filter_upwards [V.isOpen.mem_nhds (hVc (C t).2)] with p hp
      exact hG p hp
  obtain ⟨T, hT, hT0, κ, hκ, hj⟩ :=
    traj_cost_of_flowDensity hψ hc₀ hcomp hq hG hnat hcov hc hwW hwin γ hγ
  exact ⟨T, hT, hT0, κ, hκ, fun j => ⟨(hj j).1.trans (wVarOn_mono_weight hww' _ _),
    (hj j).2.trans (wVarOn_mono_weight hww' _ _)⟩⟩

/-- **The lift does not vanish where `G` is a local biholomorphism over a regular point**: if `G` is
holomorphic and injective near `y` and `q` does not vanish at `G y`, then neither does the lift. -/
theorem liftQD_ne_zero_of_injOn {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {y : Y}
    (hG : ∀ᶠ y' in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y') (hinj : ∃ U ∈ 𝓝 y, InjOn G U)
    (hq0 : q (G y) (chartAt ℂ (G y) (G y)) ≠ 0) : liftQD q G y (chartAt ℂ y y) ≠ 0 := by
  set κ := chartAt ℂ y with hκ
  have hy0 : y ∈ κ.source := mem_chart_source ℂ y
  have hGc : ContinuousAt G y := hG.self_of_nhds.continuousAt
  have hsymm : Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
    have := κ.continuousAt_symm (κ.map_source hy0)
    rw [ContinuousAt, κ.left_inv hy0] at this
    exact this
  obtain ⟨U, hU, hUinj⟩ := hinj
  have hev : ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (κ.symm z) ∧
      G (κ.symm z) ∈ (chartAt ℂ (G y)).source ∧ κ.symm z ∈ U :=
    Filter.Eventually.and (show ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target from
      κ.open_target.mem_nhds (κ.map_source hy0)) ((hsymm.eventually hG).and
      ((hsymm.eventually (hGc.preimage_mem_nhds
        ((chartAt ℂ (G y)).open_source.mem_nhds (mem_chart_source ℂ (G y))))).and
        (hsymm.eventually hU)))
  set P : ℂ → ℂ := fun z => chartAt ℂ (G y) (G (κ.symm z)) with hP
  have hd : ∀ᶠ z in 𝓝 (κ y), DifferentiableAt ℂ P z := by
    filter_upwards [hev] with z hz
    exact differentiableAt_chartExpr (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas (G y)) ⟨hz.1, hz.2.2.1⟩ hz.2.1
  have hPinj : ∃ U' ∈ 𝓝 (κ y), InjOn P U' := by
    refine ⟨{z | z ∈ κ.target ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (κ.symm z) ∧
      G (κ.symm z) ∈ (chartAt ℂ (G y)).source ∧ κ.symm z ∈ U}, hev, ?_⟩
    intro z₁ h₁ z₂ h₂ h12
    have e1 : G (κ.symm z₁) = G (κ.symm z₂) := (chartAt ℂ (G y)).injOn h₁.2.2.1 h₂.2.2.1 h12
    have e2 : κ.symm z₁ = κ.symm z₂ := hUinj h₁.2.2.2 h₂.2.2.2 e1
    exact κ.symm.injOn h₁.1 h₂.1 e2
  have hne := (hasStrictDerivAt_deriv_ne_zero_of_injOn hd hPinj).2
  have hPy : P (κ y) = chartAt ℂ (G y) (G y) := by
    show chartAt ℂ (G y) (G (κ.symm (κ y))) = _
    rw [κ.left_inv hy0]
  have hsrc : G (κ.symm (κ y)) ∈ (chartAt ℂ (G y)).source := by
    rw [κ.left_inv hy0]
    exact mem_chart_source ℂ (G y)
  have hGy : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (κ.symm (κ y)) := by
    rw [κ.left_inv hy0]
    exact hG.self_of_nhds
  rw [liftQD_eq_target_chart hq (κ.map_source hy0) hGy hsrc]
  show q (G y) (P (κ y)) * deriv P (κ y) ^ 2 ≠ 0
  rw [hPy]
  exact mul_ne_zero hq0 (pow_ne_zero 2 hne)

/-- **Case (e) with the flow-density weight** (composite of `wLength_eq_top_case_e`,
`hcost_of_flowDensity` and `liftQD_ne_zero_of_injOn`): a loop meeting the covering locus `Vc` and
its complement has infinite length for any weight `w' ≥ w` that is `⊤` on the lifted critical set,
provided its projection is a leaf path on compact subintervals inside `Vc`. -/
theorem wLength_eq_top_case_e_flow {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [IsManifold 𝓘(ℂ) ω X] [MetricSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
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
    {w' : Y → ℝ≥0∞} (hww' : ∀ y, w y ≤ w' y) (hwE : ∀ y ∈ Vc, G y ∈ s26v_E q → w' y = ⊤)
    (γ : C(Icc (0 : ℝ) 1, Y))
    (hloop : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨1, right_mem_Icc.2 zero_le_one⟩)
    (hleaf : ∀ s r (hsr : s ≤ r), 0 ≤ s → r ≤ 1 →
      (∀ v ∈ Icc s r, IccExtend zero_le_one γ v ∈ Vc) →
      IsLeafPath q (fun v => (G ∘ IccExtend zero_le_one γ) (projIcc s r hsr v)))
    (ha : ∃ a, γ a ∈ Vc) (hb : ∃ b, γ b ∉ Vc) : wLength w' γ = ⊤ := by
  have hreg : ∀ y ∈ Vc, q (G y) (chartAt ℂ (G y) (G y)) ≠ 0 →
      liftQD q G y (chartAt ℂ y y) ≠ 0 := fun y hy hq0 =>
    liftQD_ne_zero_of_injOn hq (by
      filter_upwards [V.isOpen.mem_nhds (hVc hy)] with p hp
      exact hG p hp) (hinj y hy) hq0
  exact wLength_eq_top_case_e hq hVco hVR cov hcR hπ hwE
    (hcost_of_flowDensity hψ hc₀ hcomp hq hG hnat hcov hc hwW hwin hπ hVc hreg hww')
    γ hloop hleaf ha hb
end Thurston
