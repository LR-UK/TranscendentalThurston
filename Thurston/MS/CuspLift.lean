module

public import Thurston.MS.HoloDiscCover

@[expose] public section

/-! # Cusps of a punctured surface do not swallow lenses (surface part)

Let `π` be a holomorphic disc covering of `X ∖ A` (`IsHoloDiscCover A π`), `X` a compact
Riemann surface and `A` finite.

* `exists_cusp_lift`: for a holomorphic punctured-disc parametrisation `φ` around a mark
  (`φ 0 ∈ A`, `φ u ∉ A` for `0 < ‖u‖ < ρ`), the map `ζ ↦ φ (exp ζ)` on `{Re ζ < log ρ}` lifts
  through `π` to a holomorphic `ι` with `ι (ζ + 2πi) = γ (ι ζ)` for a disc automorphism `γ ≠ id`.
  If `γ = id`, then `ι` descends to a bounded holomorphic map on the punctured disc. Its removable
  singularity value `p` gives `π p = φ 0 ∈ A` if `‖p‖ < 1`, and contradicts the maximum modulus
  principle if `‖p‖ = 1`.
* `exists_compact_core`: there is a compact `K ⊆ X ∖ A` such that every point of the unit
  circle is a limit of points `w ∈ Δ` with `π w ∈ K`. Otherwise some lens `Δ ∩ ball ξ ε` maps into
  a single punctured chart disc around a mark. Lifting through `exp` and using uniqueness of
  lifts puts the lens inside `ι {Re ζ ≤ log r}`, against `false_of_lens_subset_cusp`.
-/

open Set Metric Filter Topology Complex
open scoped Manifold

namespace Thurston.MS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **The lift of a cusp.** -/
theorem exists_cusp_lift [T2Space X] (hπ : IsHoloDiscCover A π) {φ : ℂ → X} {ρ : ℝ}
    (hρ : 0 < ρ) (hφA : ∀ u : ℂ, ‖u‖ < ρ → u ≠ 0 → φ u ∉ A) (hφ0 : φ 0 ∈ A)
    (hφc : ContinuousAt φ 0)
    (hφd : ∀ u : ℂ, ‖u‖ < ρ → u ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ u)
    {ζ₀ e₀ : ℂ} (hζ₀ : ζ₀.re < Real.log ρ) (he₀ : ‖e₀‖ < 1) (hπe : π e₀ = φ (exp ζ₀)) :
    ∃ ι γ : ℂ → ℂ, DifferentiableOn ℂ ι {ζ | ζ.re < Real.log ρ} ∧
      (∀ ζ : ℂ, ζ.re < Real.log ρ → ‖ι ζ‖ < 1 ∧ π (ι ζ) = φ (exp ζ)) ∧ ι ζ₀ = e₀ ∧
      IsDiskAutPlus γ ∧ (∃ z : ℂ, ‖z‖ < 1 ∧ γ z ≠ z) ∧
      ∀ ζ : ℂ, ζ.re < Real.log ρ → ι (ζ + 2 * Real.pi * I) = γ (ι ζ) := by
  set H : Set ℂ := {ζ | ζ.re < Real.log ρ} with hHdef
  have hHo : IsOpen H := isOpen_lt continuous_re continuous_const
  have hHc : Convex ℝ H := convex_halfSpace_re_lt _
  have hexpH : ∀ ζ ∈ H, ‖exp ζ‖ < ρ := fun ζ hζ => by
    rw [norm_exp]; exact (Real.lt_log_iff_exp_lt hρ).1 hζ
  set g : ℂ → X := fun ζ => φ (exp ζ) with hgdef
  have hgd : ∀ ζ ∈ H, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g ζ := fun ζ hζ =>
    (hφd _ (hexpH ζ hζ) (exp_ne_zero ζ)).comp ζ
      (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
  have hgc : ContinuousOn g H := fun ζ hζ => (hgd ζ hζ).continuousAt.continuousWithinAt
  have hgA : ∀ ζ ∈ H, g ζ ∉ A := fun ζ hζ => hφA _ (hexpH ζ hζ) (exp_ne_zero ζ)
  obtain ⟨ι, hιc, hι, hι0⟩ := hπ.exists_lift hHo hHc hgc hgA hζ₀ he₀ hπe
  have hιd : DifferentiableOn ℂ ι H := fun ζ hζ =>
    (hπ.differentiableAt_of_lift (hιc.continuousAt (hHo.mem_nhds hζ)) (hι ζ hζ).1
      (by filter_upwards [hHo.mem_nhds hζ] with z hz using (hι z hz).2)
      (hgd ζ hζ)).differentiableWithinAt
  -- the deck transformation of the loop around the puncture
  set c : ℂ := 2 * Real.pi * I with hcdef
  have hreT : ∀ (ζ : ℂ) (n : ℤ), (ζ + n * c).re = ζ.re := fun ζ n => by simp [hcdef]
  have hT : ∀ ζ ∈ H, ζ + c ∈ H := fun ζ hζ => by
    have := hreT ζ 1
    simp only [Int.cast_one, one_mul] at this
    show (ζ + c).re < _
    rw [this]; exact hζ
  have hgper : ∀ ζ, g (ζ + c) = g ζ := fun ζ => by
    show φ (exp (ζ + c)) = φ (exp ζ)
    rw [hcdef, exp_periodic ζ]
  have hζ₀c := hT ζ₀ hζ₀
  obtain ⟨γ, hγ, hγw, hγπ⟩ := hπ.exists_deck (hι ζ₀ hζ₀).1 (hι _ hζ₀c).1
    (by rw [(hι ζ₀ hζ₀).2, (hι _ hζ₀c).2, hgper])
  have hγc : ContinuousOn γ (ball 0 1) :=
    fun z hz => (isDiskAutPlus_differentiableAt γ hγ z
      (mem_ball_zero_iff.1 hz)).continuousAt.continuousWithinAt
  have hιγ : EqOn (fun ζ => ι (ζ + c)) (fun ζ => γ (ι ζ)) H := by
    refine hπ.eqOn_of_lift hHo hHc (hιc.comp (by fun_prop) hT)
      (hγc.comp hιc fun ζ hζ => mem_ball_zero_iff.2 (hι ζ hζ).1)
      (fun ζ hζ => (hι _ (hT ζ hζ)).1)
      (fun ζ hζ => isDiskAutPlus_mapsTo_disk γ hγ _ (hι ζ hζ).1) (fun ζ hζ => ?_) hζ₀
      hγw.symm
    show π (ι (ζ + c)) = π (γ (ι ζ))
    rw [(hι _ (hT ζ hζ)).2, hγπ _ (hι ζ hζ).1, (hι ζ hζ).2, hgper]
  refine ⟨ι, γ, hιd, hι, hι0, hγ, ?_, fun ζ hζ => hιγ hζ⟩
  -- `γ ≠ id`
  by_contra! hid
  have hper1 : ∀ ζ ∈ H, ι (ζ + c) = ι ζ := fun ζ hζ => by
    have h := hιγ hζ
    simp only at h
    rw [h]; exact hid _ (hι ζ hζ).1
  have hmemZ : ∀ ζ ∈ H, ∀ n : ℤ, ζ + n * c ∈ H := fun ζ hζ n => by
    show (ζ + n * c).re < _
    rw [hreT]; exact hζ
  have hperZ : ∀ n : ℤ, ∀ ζ ∈ H, ι (ζ + n * c) = ι ζ := by
    intro n
    induction n using Int.induction_on with
    | zero => intro ζ _; simp
    | succ i ih =>
      intro ζ hζ
      have h1 : ζ + ((i : ℤ) + 1 : ℤ) * c = (ζ + (i : ℤ) * c) + c := by push_cast; ring
      rw [h1, hper1 _ (hmemZ ζ hζ _), ih ζ hζ]
    | pred i ih =>
      intro ζ hζ
      have h1 : ζ + (-(i : ℤ) : ℤ) * c = (ζ + (-(i : ℤ) - 1 : ℤ) * c) + c := by push_cast; ring
      rw [← ih ζ hζ, h1, hper1 _ (hmemZ ζ hζ _)]
  have hexpeq : ∀ ζ ∈ H, ∀ ζ' ∈ H, exp ζ = exp ζ' → ι ζ = ι ζ' := by
    intro ζ hζ ζ' hζ' h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    rw [hn]
    exact hperZ n ζ' hζ'
  -- the descended map on the punctured disc
  set P : Set ℂ := ball 0 ρ \ {0} with hPdef
  have hPo : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hlogH : ∀ u ∈ P, log u ∈ H := fun u hu => by
    show (log u).re < _
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.2 hu.2) (mem_ball_zero_iff.1 hu.1)
  set f : ℂ → ℂ := fun u => ι (log u) with hfdef
  have hfP : ∀ u ∈ P, ‖f u‖ < 1 := fun u hu => (hι _ (hlogH u hu)).1
  have hfd : DifferentiableOn ℂ f P := by
    intro u hu
    have hu0 : u ≠ 0 := hu.2
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases mem_slitPlane_or_neg_mem_slitPlane hu0 with hs | hs
    · exact (hιd.differentiableAt (hHo.mem_nhds (hlogH u hu))).comp u (differentiableAt_log hs)
    · set L : ℂ → ℂ := fun v => log (-v) + Real.pi * I with hL
      have hLH : ∀ v ∈ P, L v ∈ H := fun v hv => by
        show (log (-v) + Real.pi * I).re < _
        simp only [add_re, log_re, norm_neg, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero]
        exact Real.log_lt_log (norm_pos_iff.2 hv.2) (mem_ball_zero_iff.1 hv.1)
      have hLexp : ∀ v ∈ P, exp (L v) = exp (log v) := fun v hv => by
        have hv0 : v ≠ 0 := hv.2
        simp only [hL, exp_add, exp_log (neg_ne_zero.2 hv0), exp_log hv0, exp_pi_mul_I]
        ring
      have hLd : DifferentiableAt ℂ L u :=
        ((differentiableAt_log hs).comp u differentiable_neg.differentiableAt).add_const _
      have hev : f =ᶠ[𝓝 u] ι ∘ L := by
        filter_upwards [hPo.mem_nhds hu] with v hv
        exact hexpeq _ (hlogH v hv) _ (hLH v hv) (hLexp v hv).symm
      exact ((hιd.differentiableAt (hHo.mem_nhds (hLH u hu))).comp u hLd).congr_of_eventuallyEq
        hev
  have hρn : ball (0 : ℂ) ρ ∈ 𝓝 0 := ball_mem_nhds 0 hρ
  have hbdd : BddAbove (norm ∘ f '' P) :=
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (hfP u hu).le⟩
  classical
  set p := limUnder (𝓝[≠] (0 : ℂ)) f with hpdef
  have hfd' : DifferentiableOn ℂ (Function.update f 0 p) (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove hρn hfd hbdd
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 p) :=
    continuousAt_update_same.1 ((hfd'.continuousOn).continuousAt hρn)
  have hPev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ P := sdiff_mem_nhdsWithin_compl hρn {0}
  have hpn : ‖p‖ ≤ 1 :=
    le_of_tendsto hlim.norm (hPev.mono fun u hu => (hfP u hu).le)
  rcases hpn.lt_or_eq with hp | hp
  · -- `π p = φ 0 ∈ A`
    have h1 : Tendsto (fun u => π (f u)) (𝓝[≠] 0) (𝓝 (π p)) :=
      (hπ.continuousAt hp).tendsto.comp hlim
    have h2 : (fun u => π (f u)) =ᶠ[𝓝[≠] 0] φ := by
      filter_upwards [hPev] with u hu
      rw [(hι _ (hlogH u hu)).2]
      simp only [hgdef, exp_log hu.2]
    have h3 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := hφc.tendsto.mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique (h1.congr' h2) h3
    exact hπ.not_mem p hp (this ▸ hφ0)
  · -- maximum modulus
    have hmax : IsLocalMax (norm ∘ Function.update f 0 p) 0 := by
      refine Filter.mem_of_superset hρn fun y hy => ?_
      show ‖Function.update f 0 p y‖ ≤ ‖Function.update f 0 p 0‖
      rw [Function.update_self, hp]
      by_cases hy0 : y = 0
      · subst hy0; rw [Function.update_self, hp]
      · rw [Function.update_of_ne hy0]; exact (hfP y ⟨hy, hy0⟩).le
    have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (Function.update f 0 p) z := by
      filter_upwards [hρn] with z hz using hfd'.differentiableAt (isOpen_ball.mem_nhds hz)
    have heq := Complex.norm_eventually_eq_of_isLocalMax hd hmax
    obtain ⟨u, hu1, hu2⟩ := ((heq.filter_mono nhdsWithin_le_nhds).and hPev).exists
    rw [Function.update_of_ne hu2.2, Function.update_self] at hu1
    exact (hfP u hu2).ne (hu1.trans hp)

/-- **The compact core.** There is a compact `K ⊆ X ∖ A` such that every point of the unit
circle is a limit of points of `π⁻¹ K ∩ Δ`. -/
theorem exists_compact_core [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X]
    (hA : A.Finite) (hπ : IsHoloDiscCover A π) :
    ∃ K : Set X, IsCompact K ∧ (∀ y ∈ K, y ∉ A) ∧
      ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ε > 0, ∃ w : ℂ, ‖w‖ < 1 ∧ w ∈ ball ξ ε ∧ π w ∈ K := by
  obtain ⟨W, hW, hWd⟩ := hA.t2_separation
  -- chart discs around the marks
  have hρex : ∀ a ∈ A, ∃ ρ > (0 : ℝ), ∀ u : ℂ, ‖u‖ < ρ →
      chartAt ℂ a a + u ∈ (chartAt ℂ a).target ∧
      (chartAt ℂ a).symm (chartAt ℂ a a + u) ∈ W a ∧
      ((chartAt ℂ a).symm (chartAt ℂ a a + u) ∈ A → u = 0) := by
    intro a ha
    set e := chartAt ℂ a with he
    have hsrc : a ∈ e.source := mem_chart_source ℂ a
    have htgt : e a ∈ e.target := e.map_source hsrc
    have hopen : IsOpen (W a ∩ (A \ {a})ᶜ) :=
      (hW a).2.inter (hA.subset sdiff_subset).isClosed.isOpen_compl
    have hmem : W a ∩ (A \ {a})ᶜ ∈ 𝓝 (e.symm (e a)) := by
      rw [e.left_inv hsrc]
      exact hopen.mem_nhds ⟨(hW a).1, fun h => h.2 rfl⟩
    have hT : e.target ∩ e.symm ⁻¹' (W a ∩ (A \ {a})ᶜ) ∈ 𝓝 (e a) :=
      inter_mem (e.open_target.mem_nhds htgt) ((e.continuousAt_symm htgt).preimage_mem_nhds hmem)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hT
    refine ⟨ρ, hρ, fun u hu => ?_⟩
    have hmemb : e a + u ∈ ball (e a) ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu
    obtain ⟨h1, h2, h3⟩ := hball hmemb
    refine ⟨h1, h2, fun hA' => ?_⟩
    have hsa : e.symm (e a + u) = a := by
      by_contra hne
      exact h3 ⟨hA', hne⟩
    have : e a + u = e a := by
      refine e.symm.injOn (by simpa using h1) (by simpa using htgt) ?_
      rw [hsa, e.left_inv hsrc]
    simpa using this
  choose ρ hρpos hρ using hρex
  set V : ∀ a ∈ A, Set X := fun a ha =>
    (chartAt ℂ a).source ∩ chartAt ℂ a ⁻¹' ball (chartAt ℂ a a) (ρ a ha / 2) with hVdef
  have hVo : ∀ a (ha : a ∈ A), IsOpen (V a ha) := fun a ha =>
    (chartAt ℂ a).isOpen_inter_preimage isOpen_ball
  have hVW : ∀ a (ha : a ∈ A), V a ha ⊆ W a := by
    intro a ha y hy
    obtain ⟨hys, hyb⟩ := hy
    have hu : ‖chartAt ℂ a y - chartAt ℂ a a‖ < ρ a ha := by
      have := mem_ball_iff_norm.1 hyb
      linarith [hρpos a ha]
    have := (hρ a ha _ hu).2.1
    rwa [add_sub_cancel, (chartAt ℂ a).left_inv hys] at this
  set K : Set X := (⋃ (a) (ha : a ∈ A), V a ha)ᶜ with hKdef
  have hKo : IsOpen (⋃ (a) (ha : a ∈ A), V a ha) :=
    isOpen_iUnion fun a => isOpen_iUnion fun ha => hVo a ha
  refine ⟨K, hKo.isClosed_compl.isCompact, fun y hy hyA => hy ?_, ?_⟩
  · refine mem_iUnion₂.2 ⟨y, hyA, mem_chart_source ℂ y, ?_⟩
    exact mem_ball_self (half_pos (hρpos y hyA))
  intro ξ hξ ε hε
  by_contra! hcon
  -- the lens
  set N : Set ℂ := ball 0 1 ∩ ball ξ ε with hNdef
  have hNo : IsOpen N := isOpen_ball.inter isOpen_ball
  have hNc : Convex ℝ N := (convex_ball _ _).inter (convex_ball _ _)
  have hNV : ∀ w ∈ N, π w ∈ ⋃ (a) (ha : a ∈ A), V a ha := fun w hw => by
    have := hcon w (mem_ball_zero_iff.1 hw.1) hw.2
    simpa [hKdef] using this
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by have := min_le_right ε 1; rw [hδ]; linarith
  have hδε : δ < ε := by have := min_le_left ε 1; rw [hδ]; linarith
  set w₀ : ℂ := ((1 - δ : ℝ) : ℂ) * ξ with hw₀
  have hw₀N : w₀ ∈ N := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [hw₀, norm_mul, hξ, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_ball, dist_eq_norm]
      have : w₀ - ξ = -((δ : ℝ) : ℂ) * ξ := by rw [hw₀]; push_cast; ring
      rw [this, norm_mul, norm_neg, hξ, mul_one, norm_real, Real.norm_of_nonneg hδpos.le]
      exact hδε
  obtain ⟨a₀, ha₀, hw₀V⟩ := mem_iUnion₂.1 (hNV w₀ hw₀N)
  -- the lens maps into a single chart disc
  have hNV₀ : ∀ w ∈ N, π w ∈ V a₀ ha₀ := by
    have hsub : π '' N ⊆ V a₀ ha₀ := by
      refine IsPreconnected.subset_left_of_subset_union (hVo a₀ ha₀)
        (v := ⋃ (a) (ha : a ∈ A) (_ : a ≠ a₀), V a ha)
        (isOpen_iUnion fun a => isOpen_iUnion fun ha => isOpen_iUnion fun _ => hVo a ha) ?_ ?_
        ⟨π w₀, mem_image_of_mem _ hw₀N, hw₀V⟩
        (hNc.isPreconnected.image _ (hπ.continuousOn_ball.mono inter_subset_left))
      · refine Set.disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨a, ha, hne, hya⟩ := by simpa only [mem_iUnion] using hy'
        exact Set.disjoint_left.1 (hWd ha₀ ha (Ne.symm hne)) (hVW a₀ ha₀ hy) (hVW a ha hya)
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 (hNV w hw)
        by_cases h : a = a₀
        · subst h; exact Or.inl hwa
        · exact Or.inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨ha, mem_iUnion.2 ⟨h, hwa⟩⟩⟩)
    exact fun w hw => hsub (mem_image_of_mem _ hw)
  -- the chart at `a₀`
  set e := chartAt ℂ a₀ with he
  set z₀ := e a₀ with hz₀
  set ρ₀ := ρ a₀ ha₀ with hρ₀
  have hρ₀pos : 0 < ρ₀ := hρpos a₀ ha₀
  set r := ρ₀ / 2 with hr
  have hrpos : 0 < r := half_pos hρ₀pos
  have hrρ : r < ρ₀ := half_lt_self hρ₀pos
  set φ : ℂ → X := fun u => e.symm (z₀ + u) with hφ
  have hφA : ∀ u : ℂ, ‖u‖ < ρ₀ → u ≠ 0 → φ u ∉ A := fun u hu hu0 hA' =>
    hu0 ((hρ a₀ ha₀ u hu).2.2 hA')
  have hφ0 : φ 0 ∈ A := by
    simp only [hφ, add_zero, hz₀, e.left_inv (mem_chart_source ℂ a₀)]; exact ha₀
  have hφc : ContinuousAt φ 0 :=
    ContinuousAt.comp (g := e.symm) (f := fun u => z₀ + u)
      (e.continuousAt_symm (hρ a₀ ha₀ 0 (by simpa using hρ₀pos)).1) (by fun_prop)
  have hφd : ∀ u : ℂ, ‖u‖ < ρ₀ → u ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ u := fun u hu _ =>
    MDifferentiableAt.comp (g := e.symm) (f := fun u => z₀ + u) u
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a₀) (hρ a₀ ha₀ u hu).1)
      (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
  -- the lift of the lens through `exp`
  set U : ℂ → ℂ := fun w => e (π w) - z₀ with hU
  have hUφ : ∀ w ∈ N, φ (U w) = π w := fun w hw => by
    simp only [hφ, hU, add_sub_cancel, e.left_inv (hNV₀ w hw).1]
  have hUr : ∀ w ∈ N, ‖U w‖ < r := fun w hw => mem_ball_iff_norm.1 (hNV₀ w hw).2
  have hU0 : ∀ w ∈ N, U w ≠ 0 := fun w hw h0 => by
    have h1 : e (π w) = e a₀ := sub_eq_zero.1 h0
    have h2 : π w = a₀ := e.injOn (hNV₀ w hw).1 (mem_chart_source ℂ a₀) h1
    exact hπ.not_mem w (mem_ball_zero_iff.1 hw.1) (h2 ▸ ha₀)
  have hUc : ContinuousOn U N :=
    (e.continuousOn.comp (hπ.continuousOn_ball.mono inter_subset_left)
      fun w hw => (hNV₀ w hw).1).sub continuousOn_const
  have hNsc : IsSimplyConnected N := by
    have := hNc.contractibleSpace ⟨w₀, hw₀N⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨ℓ, hℓc, hℓ⟩ := Complex.exists_continuousOn_eqOn_exp_comp hNsc hNo hUc
    (by rintro ⟨w, hw, h0⟩; exact hU0 w hw h0)
  have hℓe : ∀ w ∈ N, exp (ℓ w) = U w := fun w hw => hℓ hw
  have hℓre : ∀ w ∈ N, (ℓ w).re < Real.log r := fun w hw => by
    rw [Real.lt_log_iff_exp_lt hrpos, ← norm_exp, hℓe w hw]
    exact hUr w hw
  have hℓH : ∀ w ∈ N, (ℓ w).re < Real.log ρ₀ := fun w hw =>
    (hℓre w hw).trans (Real.log_lt_log hrpos hrρ)
  -- the cusp lift, normalised at `w₀`
  obtain ⟨ι, γ, hιd, hι, hι0, hγ, hγid, hιγ⟩ := exists_cusp_lift hπ hρ₀pos hφA hφ0 hφc hφd
    (hℓH w₀ hw₀N) (mem_ball_zero_iff.1 hw₀N.1) (by rw [hℓe w₀ hw₀N, hUφ w₀ hw₀N])
  have hlensEq : EqOn (fun w => ι (ℓ w)) id N := by
    refine hπ.eqOn_of_lift hNo hNc (hιd.continuousOn.comp hℓc fun w hw => hℓH w hw)
      continuousOn_id (fun w hw => (hι _ (hℓH w hw)).1) (fun w hw => mem_ball_zero_iff.1 hw.1)
      (fun w hw => ?_) hw₀N hι0
    simp only [id]
    rw [(hι _ (hℓH w hw)).2, hℓe w hw, hUφ w hw]
  exact false_of_lens_subset_cusp hιd (fun ζ hζ => (hι ζ hζ).1) hγ hγid hιγ
    (Real.log_lt_log hrpos hrρ) hξ hε fun w hw hwξ =>
      ⟨ℓ w, (hℓre w ⟨mem_ball_zero_iff.2 hw, hwξ⟩).le,
        hlensEq ⟨mem_ball_zero_iff.2 hw, hwξ⟩⟩

end Thurston.MS
