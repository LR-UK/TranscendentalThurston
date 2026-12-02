module

public import Thurston.Cylinder.AreaNull

@[expose] public section

/-! # Trajectories through holomorphic maps (Stage 5.2, step 3a/3b)

Li–Zhong's unit-speed horizontal trajectories (`s26v_IsTrajAt`) are transported through a holomorphic
map `p : X' → X` with `p^* q = qh`:

* `s26v_trajAt_comp`: if `ch` is a trajectory of `qh` at `t`, then `p ∘ ch` is a trajectory of `q` at
  `t`. The relation `p^* q = qh` is imposed near `ch t` in the chart form of Li–Zhong's branched lift
  (`s82lc_lift_teichmullerMap_double_cover_ext`).

This is the step "the projection of a trajectory on the branched double cover is a trajectory
downstairs" in the route for 3a/3b of `docs/DENSITY-PLAN.md`.
-/

open Set Filter Topology MeasureTheory LiZhongQC Function
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X']
  [ChartedSpace ℂ X']

/-- The local expression of `p` at `y` in the preferred charts. -/
def trajChartExpr (p : X' → X) (y : X') (w : ℂ) : ℂ :=
  chartAt ℂ (p y) (p ((chartAt ℂ y).symm w))

/-- **Transport of trajectories.** If `ch` is a unit-speed horizontal trajectory of `qh` at `t`, `p` is
continuous at `ch t` with local expression `P` differentiable at the chart point, and
`qh = (q ∘ P) · P'²` near the chart point, then `p ∘ ch` is a unit-speed horizontal trajectory of `q`
at `t`. -/
theorem s26v_trajAt_comp {qh : X' → ℂ → ℂ} {q : X → ℂ → ℂ} {p : X' → X} {ch : ℝ → X'} {t : ℝ}
    (hc : s26v_IsTrajAt qh ch t) (hp : ContinuousAt p (ch t))
    (hP : DifferentiableAt ℂ (trajChartExpr p (ch t)) (chartAt ℂ (ch t) (ch t)))
    (hrel : ∀ᶠ z in 𝓝 (chartAt ℂ (ch t) (ch t)),
      qh (ch t) z = q (p (ch t)) (trajChartExpr p (ch t) z) *
        deriv (trajChartExpr p (ch t)) z ^ 2) :
    s26v_IsTrajAt q (p ∘ ch) t := by
  obtain ⟨hcont, v, hv, hqv⟩ := hc
  set y := ch t with hy
  set κ := chartAt ℂ y with hκ
  set P := trajChartExpr p y with hPdef
  refine ⟨hp.comp hcont, deriv P (κ y) * v, ?_, ?_⟩
  · have hev : (fun s => chartAt ℂ ((p ∘ ch) t) ((p ∘ ch) s)) =ᶠ[𝓝 t]
        P ∘ fun s => κ (ch s) := by
      filter_upwards [hcont.preimage_mem_nhds (κ.open_source.mem_nhds (mem_chart_source ℂ y))]
        with s hs
      show chartAt ℂ (p y) (p (ch s)) = chartAt ℂ (p y) (p (κ.symm (κ (ch s))))
      rw [κ.left_inv hs]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact hP.hasDerivAt.comp t hv
  · have h1 := hrel.self_of_nhds
    have h2 : P (κ y) = chartAt ℂ (p y) (p y) := by
      show chartAt ℂ (p y) (p (κ.symm (κ y))) = _
      rw [κ.left_inv (mem_chart_source ℂ y)]
    rw [h2] at h1
    show q (p y) (chartAt ℂ (p y) (p y)) * (deriv P (κ y) * v) ^ 2 = 1
    rw [mul_pow, ← mul_assoc, ← h1]
    exact hqv

/-- **The critical set downstairs, from a branched cover.** Let `pr : X' → Z` be a surjection from a
closed surface onto `Z`, let `ι : Y → Z` be injective, and let only finitely many points of `X'`
lie over `Z ∖ ι(Y)`. Let `qh ≠ 0` be holomorphic on `X'` and, away from those finitely many points,
equal to the pullback of `q` by `g = ι⁻¹ ∘ pr` (chart form). Then the critical set `s26v_E q` of
`q` on `Y` has area zero.

**Proof.** Every `p ∈ s26v_E q` is `g y` for some `y`. If `y` is on a bi-infinite trajectory `ĉ`
of `qh` avoiding the branch points, then `g ∘ ĉ` is a bi-infinite trajectory of `q` through `p`
(`s26v_trajAt_comp`), which is impossible. So `y ∈ s26v_E qh`, or `ĉ` passes through a branch point
`b` and, by uniqueness (`s26v_traj_unique`), `y` lies on the trajectory chosen through `b`. These sets
are area-null (`s26v_E_null`, `s26v_b_image_null`), and so is their image under the holomorphic
`g` (`IsAreaNull.image`). For vertical trajectories apply it to `-q` and `-qh`. -/
theorem isAreaNull_s26v_E_of_cover {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [Nonempty Y]
    [T2Space X'] [ConnectedSpace X'] [IsManifold 𝓘(ℂ) ω X'] [CompactSpace X']
    [SecondCountableTopology X']
    {qh : X' → ℂ → ℂ} (hqh : IsHolQuadDiff qh) (hne : qh ≠ 0) {q : Y → ℂ → ℂ}
    {pr : X' → Z} {ι : Y → Z} (hι : Injective ι) (hsurj : ∀ s, ∃ y, pr y = ι s)
    (hfin : (pr ⁻¹' (range ι)ᶜ).Finite)
    (hg : ∀ y, pr y ∈ range ι → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFun ι ∘ pr) y)
    (hP : ∀ y, pr y ∈ range ι →
      DifferentiableAt ℂ (trajChartExpr (invFun ι ∘ pr) y) (chartAt ℂ y y))
    (hrel : ∀ y, pr y ∈ range ι → ∀ᶠ z in 𝓝 (chartAt ℂ y y),
      qh y z = q ((invFun ι ∘ pr) y) (trajChartExpr (invFun ι ∘ pr) y z) *
        deriv (trajChartExpr (invFun ι ∘ pr) y) z ^ 2) :
    IsAreaNull (s26v_E q) := by
  classical
  set g := invFun ι ∘ pr with hgdef
  set Bs := pr ⁻¹' (range ι)ᶜ with hBs
  set N : Set X' := s26v_E qh ∪ ⋃ b : Bs, range (s26v_traj qh (b : X')) with hN
  have hNnull : IsAreaNull N := by
    refine (isAreaNull_s26v_E hqh hne).union ?_
    have : Countable Bs := hfin.countable.to_subtype
    refine isAreaNull_iUnion fun b => ?_
    by_cases hb : (b : X') ∈ s26v_E qh
    · refine (isAreaNull_s26v_E hqh hne).mono ?_
      rintro _ ⟨t, rfl⟩
      -- the chosen curve is constant
      have hconst : s26v_traj qh (b : X') = ContinuousMap.const ℝ (b : X') := by
        unfold s26v_traj
        rw [dite_eq_right_of_eq_false (eq_false hb)]
      rw [hconst]
      exact hb
    · have h := isAreaNull_trajImage hqh (c := s26v_traj qh (b : X')) (J := univ)
        fun t _ => (s26v_traj_spec hb).1 t
      rwa [image_univ] at h
  have hI : IsAreaNull (g '' (N ∩ pr ⁻¹' range ι)) :=
    (hNnull.mono inter_subset_left).image (O := pr ⁻¹' range ι) (fun y hy => hg y hy)
      inter_subset_right
  refine hI.mono ?_
  · intro p hp
    obtain ⟨y, hy⟩ := hsurj p
    have hgy : g y = p := by
      show invFun ι (pr y) = p
      rw [hy]; exact leftInverse_invFun hι p
    refine ⟨y, ⟨?_, ⟨p, hy.symm⟩⟩, hgy⟩
    by_contra hyN
    have hyE : y ∉ s26v_E qh := fun h => hyN (Or.inl h)
    obtain ⟨hc, hc0⟩ := s26v_traj_spec hyE
    set c := s26v_traj qh y with hcdef
    by_cases hall : ∀ t, pr (c t) ∈ range ι
    · apply hp
      have hcont : Continuous (g ∘ c) := continuous_iff_continuousAt.2 fun t =>
        (hg _ (hall t)).continuousAt.comp c.continuous.continuousAt
      refine ⟨⟨g ∘ c, hcont⟩, fun t => ?_, ?_⟩
      · show s26v_IsTrajAt q (g ∘ ⇑c) t
        exact s26v_trajAt_comp (ch := ⇑c) (hc t) (hg _ (hall t)).continuousAt (hP _ (hall t))
          (hrel _ (hall t))
      · show g (c 0) = p
        rw [hc0, hgy]
    · push Not at hall
      obtain ⟨t₀, ht₀⟩ := hall
      set b := c t₀ with hb
      set c' : C(ℝ, X') := c.comp ⟨fun s => s + t₀, by fun_prop⟩ with hc'def
      have hc' : s26v_IsTraj qh c' := fun s => s26v_trajAt_shift (c := c) (hc (s + t₀))
      have hc'0 : c' 0 = b := by simp [hc'def, hb]
      have hbE : b ∉ s26v_E qh := fun h => h ⟨c', hc', hc'0⟩
      obtain ⟨hd, hd0⟩ := s26v_traj_spec hbE
      apply hyN
      refine Or.inr (mem_iUnion.2 ⟨⟨b, ht₀⟩, ?_⟩)
      have hy' : y = c' (-t₀) := by simp [hc'def, ← hc0]
      rcases s26v_traj_unique hqh hd hc' (by rw [hd0, hc'0]) with h | h
      · exact ⟨-t₀, by rw [hy', h]⟩
      · exact ⟨-(-t₀), by rw [hy', h]⟩

end Thurston
