module

public import Thurston.Cylinder.LeafLoop
public import Thurston.Analysis.LimitVertical
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Thurston.Cylinder.TeichStretch
public import Thurston.Analysis.ACChord

@[expose] public section

/-! # Limits of nearly vertical curves are leaf paths (step L6(e))

If curves `γ_n → γ` (compact-open on `ℝ`) have, inside flow boxes around the points of `γ`,
transverse displacement `|Δ Im Z| ≤ δ_n → 0` on every subinterval mapped into the box (the
integrated horizontal penalty, L6(d)), then `γ` is a leaf path (`IsLeafPath`): near each parameter
`γ` stays in the box with `Im Z` constant (`re_eq_of_tendsto_horizontal` applied to `-i Z`).

* `isLeafPath_of_tendsto`, `natural_eq_sign_add` (natural coordinates agree up to `±` and translation),
  `flowCoord_eq_stretch` (the flow-box coordinate through the ray's stretch form), `unit_natural_eq`,
  `flowCoord_eq_stretch_down` (the downstairs route), `flowBox_deriv_chart` (flow-box coordinate in a fixed chart), `unit_of_naturals`,
  `analyticAt_flowCoord_comp` (flow coordinate through a holomorphic map is analytic in charts),
  `exists_locAC_flowCoord` (local AC of a flow coordinate along a curve), `isLeafPath_of_tendsto_Icc`, `im_eq_of_tendsto` (upstairs transverse constancy).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]

/-- **Limits of nearly vertical curves are leaf paths.** -/
theorem isLeafPath_of_tendsto {q : S₀ → ℂ → ℂ} {γs : ℕ → C(ℝ, S₀)} {γ : C(ℝ, S₀)}
    (hlim : Tendsto γs atTop (𝓝 γ))
    (hbox : ∀ s, ∃ (B : Set S₀) (Z : S₀ → ℂ), s26v_IsFlowBox q B Z ∧ Convex ℝ (Z '' B) ∧
      γ s ∈ B ∧ ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ n (a b : ℝ), a ≤ b → MapsTo (γs n) (Icc a b) B →
          |(Z (γs n b)).im - (Z (γs n a)).im| ≤ δ n) :
    IsLeafPath q γ := by
  intro s
  obtain ⟨B, Z, hB, hconv, hsB, δ, hδ, hbound⟩ := hbox s
  refine ⟨B, Z, hB, hconv, ?_⟩
  have hBo : IsOpen B := hB.1
  have hZc : ContinuousOn Z B := hB.2.1
  -- the rotated coordinate `ζ = -i Z` has `Re ζ = Im Z`
  set ζ : S₀ → ℂ := fun x => -(Complex.I * Z x) with hζ
  have hre : ∀ x, (ζ x).re = (Z x).im := fun x => by simp [hζ]
  have hζc : ContinuousOn ζ B := (continuousOn_const.mul hZc).neg
  have hev : ∀ᶠ s' in 𝓝 s, γ s' ∈ B :=
    γ.continuous.continuousAt.eventually (hBo.mem_nhds hsB)
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : ∀ s' ∈ Icc (s - ε / 2) (s + ε / 2), γ s' ∈ B := fun s' hs' => hP (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2])
  have hnhds : Ioo (s - ε / 2) (s + ε / 2) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hnhds] with s' hs'
  refine ⟨hball s' (Ioo_subset_Icc_self hs'), ?_⟩
  have hsub : ∀ a b : ℝ, a ∈ Icc (s - ε / 2) (s + ε / 2) → b ∈ Icc (s - ε / 2) (s + ε / 2) →
      MapsTo γ (Icc a b) B := fun a b ha hb r hr =>
    hball r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
  have hbound' : ∀ n (a b : ℝ), a ≤ b → MapsTo (γs n) (Icc a b) B →
      |(ζ (γs n b)).re - (ζ (γs n a)).re| ≤ δ n := fun n a b hab hm => by
    rw [hre, hre]; exact hbound n a b hab hm
  have hsI : s ∈ Icc (s - ε / 2) (s + ε / 2) := ⟨by linarith, by linarith⟩
  have hs'I : s' ∈ Icc (s - ε / 2) (s + ε / 2) := Ioo_subset_Icc_self hs'
  rcases le_total s s' with h | h
  · have := re_eq_of_tendsto_horizontal hBo hζc hlim hδ hbound' h (hsub s s' hsI hs'I)
    rwa [hre, hre] at this
  · have := re_eq_of_tendsto_horizontal hBo hζc hlim hδ hbound' h (hsub s' s hs'I hsI)
    rw [hre, hre] at this
    exact this.symm


/-- **Two natural coordinates agree up to sign and translation** (L6(d)/(e): the flow-box
coordinate and the inverse of the ray's natural parameter): if `ζ, ζ₁` are analytic at `z₀` with
`ζ'² = ζ₁'² = φ` near `z₀` and `φ z₀ ≠ 0`, then for one sign `σ = ±1`,
`ζ z - ζ z₀ = σ (ζ₁ z - ζ₁ z₀)` near `z₀`. -/
theorem natural_eq_sign_add {φ ζ ζ₁ : ℂ → ℂ} {z₀ : ℂ} (hζ : AnalyticAt ℂ ζ z₀)
    (hζ₁ : AnalyticAt ℂ ζ₁ z₀) (h : ∀ᶠ z in 𝓝 z₀, deriv ζ z ^ 2 = φ z)
    (h₁ : ∀ᶠ z in 𝓝 z₀, deriv ζ₁ z ^ 2 = φ z) (hne : φ z₀ ≠ 0) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ z in 𝓝 z₀, ζ z - ζ z₀ = σ * (ζ₁ z - ζ₁ z₀) := by
  have hd : ∀ (f : ℂ → ℂ) (c : ℂ), deriv (fun z => f z - c) = deriv f := fun f c => by
    funext z; exact deriv_sub_const c
  rcases eq25_3_natural_parameter_unique (φ := φ) (ζ := fun z => ζ z - ζ z₀)
      (ζ₁ := fun z => ζ₁ z - ζ₁ z₀) (hζ.sub analyticAt_const) (hζ₁.sub analyticAt_const)
      (sub_self _) (sub_self _) (by rw [hd]; exact h) (by rw [hd]; exact h₁) hne with h' | h'
  · exact ⟨1, Or.inl rfl, by filter_upwards [h'] with z hz; rw [one_mul]; exact hz⟩
  · exact ⟨-1, Or.inr rfl, by filter_upwards [h'] with z hz; rw [neg_one_mul]; exact hz⟩

/-- **The flow-box coordinate through the ray's stretch form** (L6(e), step (B) of `δ_n`): if
`Φ = N ∘ unstretch t ∘ g` near `z`, `N` is analytic and natural for `φ` (`φ(N u) N'(u)² = 1`, i.e.
`N⁻¹` natural), and `ζ` is natural for `φ` at `Φ z`, then `ζ ∘ Φ = σ · unstretch t ∘ g + κ` near
`z` for a sign `σ` (`natural_eq_sign_add` with the analytic local inverse of `N`). -/
theorem flowCoord_eq_stretch {Φ N g ζ φ : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hΦ : Φ =ᶠ[𝓝 z] N ∘ unstretch t ∘ g) (hgc : ContinuousAt g z)
    (hNa : AnalyticAt ℂ N (unstretch t (g z))) (hN' : deriv N (unstretch t (g z)) ≠ 0)
    (hnat : ∀ᶠ u in 𝓝 (unstretch t (g z)), φ (N u) * deriv N u ^ 2 = 1)
    (hζa : AnalyticAt ℂ ζ (Φ z)) (hζ : ∀ᶠ w in 𝓝 (Φ z), deriv ζ w ^ 2 = φ w) (hφ : φ (Φ z) ≠ 0) :
    ∃ σ κ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ z' in 𝓝 z, ζ (Φ z') = σ * unstretch t (g z') + κ := by
  set u₀ := unstretch t (g z) with hu₀
  have hΦz : Φ z = N u₀ := hΦ.self_of_nhds
  set L := hNa.hasStrictDerivAt.localInverse N (deriv N u₀) u₀ hN' with hL
  have hLa : AnalyticAt ℂ L (N u₀) := hNa.analyticAt_localInverse hN'
  have hright := hNa.hasStrictDerivAt.eventually_right_inverse hN'
  have hleft := hNa.hasStrictDerivAt.eventually_left_inverse hN'
  have hLu : L (N u₀) = u₀ := hleft.self_of_nhds
  have hLt : Tendsto L (𝓝 (N u₀)) (𝓝 u₀) := by
    have := hLa.continuousAt.tendsto; rwa [hLu] at this
  -- `L` is natural for `φ` near `N u₀`
  have hL' : ∀ᶠ w in 𝓝 (N u₀), deriv L w ^ 2 = φ w := by
    filter_upwards [hright.eventually_nhds, hLa.eventually_analyticAt,
      hLt.eventually hNa.eventually_analyticAt, hLt.eventually hnat, hright] with w hw hLw hNw hnw hww
    have hcomp : deriv (N ∘ L) w = deriv N (L w) * deriv L w :=
      deriv_comp w hNw.differentiableAt hLw.differentiableAt
    have hid : deriv (N ∘ L) w = 1 := by
      rw [Filter.EventuallyEq.deriv_eq (show N ∘ L =ᶠ[𝓝 w] id from hw)]; exact deriv_id w
    have h1 : deriv N (L w) * deriv L w = 1 := by rw [← hcomp, hid]
    have hNL : deriv N (L w) ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rw [hww] at hnw
    have : deriv L w ^ 2 * deriv N (L w) ^ 2 = 1 := by rw [← mul_pow, mul_comm, h1, one_pow]
    have h2 : φ w * deriv N (L w) ^ 2 = 1 := hnw
    have hsq : deriv N (L w) ^ 2 ≠ 0 := pow_ne_zero 2 hNL
    exact mul_right_cancel₀ hsq (this.trans h2.symm)
  rw [hΦz] at hζa hζ hφ
  obtain ⟨σ, hσ, hσeq⟩ := natural_eq_sign_add hζa hLa hζ hL' hφ
  refine ⟨σ, ζ (N u₀) - σ * u₀, hσ, ?_⟩
  -- `Φ z' → N u₀` and `unstretch t (g z') → u₀`
  have hUt : Tendsto (fun z' => unstretch t (g z')) (𝓝 z) (𝓝 u₀) :=
    ((continuous_unstretch t).continuousAt.comp hgc).tendsto
  have hNt : Tendsto (fun z' => N (unstretch t (g z'))) (𝓝 z) (𝓝 (N u₀)) :=
    hNa.continuousAt.tendsto.comp hUt
  filter_upwards [hΦ, hNt.eventually hσeq, hUt.eventually hleft] with z' h1 h2 h3
  have h1' : Φ z' = N (unstretch t (g z')) := h1
  calc ζ (Φ z') = ζ (N (unstretch t (g z'))) := by rw [h1']
    _ = ζ (N u₀) + σ * (L (N (unstretch t (g z'))) - L (N u₀)) := by linear_combination h2
    _ = σ * unstretch t (g z') + (ζ (N u₀) - σ * u₀) := by
        rw [show L (N (unstretch t (g z'))) = unstretch t (g z') from h3, hLu]; ring

/-- **A coordinate with `ζ'² = 1` is `±id + κ`** near the point. -/
theorem unit_natural_eq {ζ : ℂ → ℂ} {v₀ : ℂ} (hζa : AnalyticAt ℂ ζ v₀)
    (hζ : ∀ᶠ v in 𝓝 v₀, deriv ζ v ^ 2 = 1) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ v in 𝓝 v₀, ζ v = σ * v + (ζ v₀ - σ * v₀) := by
  obtain ⟨σ, hσ, h⟩ := natural_eq_sign_add (φ := fun _ => 1) (ζ₁ := id) hζa analyticAt_id hζ
    (Filter.Eventually.of_forall fun v => by simp) one_ne_zero
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [h] with v hv
  simp only [id] at hv
  linear_combination hv

/-- **The downstairs flow-box coordinate along the projected circle** (L6(e), downstairs route): if
`Q = ζ ∘ unstretch t ∘ g` near `z` (`Q` the flow-box coordinate of `-q` read along the projection,
`ζ = Z ∘ chart⁻¹ ∘ F_p` with `ζ'² = 1` since `Z` and `F_p` are both natural for `-q`), then
`Q = σ · unstretch t ∘ g + κ` near `z`. -/
theorem flowCoord_eq_stretch_down {Q ζ g : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hQ : Q =ᶠ[𝓝 z] ζ ∘ unstretch t ∘ g) (hgc : ContinuousAt g z)
    (hζa : AnalyticAt ℂ ζ (unstretch t (g z)))
    (hζ : ∀ᶠ v in 𝓝 (unstretch t (g z)), deriv ζ v ^ 2 = 1) :
    ∃ σ κ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ z' in 𝓝 z, Q z' = σ * unstretch t (g z') + κ := by
  obtain ⟨σ, hσ, h⟩ := unit_natural_eq hζa hζ
  refine ⟨σ, ζ (unstretch t (g z)) - σ * unstretch t (g z), hσ, ?_⟩
  have hUt : Tendsto (fun z' => unstretch t (g z')) (𝓝 z) (𝓝 (unstretch t (g z))) :=
    ((continuous_unstretch t).continuousAt.comp hgc).tendsto
  filter_upwards [hQ, hUt.eventually h] with z' h1 h2
  rw [show Q z' = ζ (unstretch t (g z')) from h1, h2]

/-- **The flow-box coordinate in a fixed chart** (L6(e), downstairs route): for a flow box `(B, Z)` of
a holomorphic `r`, `Z ∘ φ_x⁻¹` has derivative `D` with `D² = r_x(w)` at every `w` in the chart
trace of `B` (preferred-chart derivative, chart transition, `s26u_law`). -/
theorem flowBox_deriv_chart [IsManifold 𝓘(ℂ) ω S₀] {r : S₀ → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {B : Set S₀} {Z : S₀ → ℂ} (hB : s26v_IsFlowBox r B Z) (x : S₀) {w : ℂ}
    (hw : w ∈ (chartAt ℂ x).target) (hwB : (chartAt ℂ x).symm w ∈ B) :
    ∃ D : ℂ, HasDerivAt (fun w' => Z ((chartAt ℂ x).symm w')) D w ∧ D ^ 2 = r x w := by
  set y := (chartAt ℂ x).symm w with hy
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  obtain ⟨D₀, hD₀, -, hD₀sq⟩ := hB.2.2.2.2 y hwB
  set τ := chartTransition y x with hτ
  have hτw : τ w = chartAt ℂ y y := rfl
  obtain ⟨hτd, -⟩ := s23_transition y x hw hyy
  have hlaw := s26u_law hr x y hw hyy
  have hev : (fun w' => Z ((chartAt ℂ x).symm w')) =ᶠ[𝓝 w]
      (fun u => Z ((chartAt ℂ y).symm u)) ∘ τ := by
    have hO : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
      (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source
    filter_upwards [hO.mem_nhds ⟨hw, hyy⟩] with w' hw'
    show Z ((chartAt ℂ x).symm w') = Z ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm w')))
    rw [(chartAt ℂ y).left_inv hw'.2]
  refine ⟨D₀ * deriv τ w, ?_, ?_⟩
  · have := HasDerivAt.comp w (hτw ▸ hD₀ : HasDerivAt (fun u => Z ((chartAt ℂ y).symm u)) D₀ (τ w))
      hτd.hasDerivAt
    exact this.congr_of_eventuallyEq hev
  · rw [mul_pow, hD₀sq, hlaw]; rfl

/-- **The composite of two natural coordinates has unit derivative** (L6(e), downstairs route): if
`F` is natural for `φ` near `v₀` (`φ(F) F'² = 1`) and `Z` has derivative `D` with `D² = φ` at the
points `F v`, then `ζ = Z ∘ F` is analytic at `v₀` with `ζ'² = 1` nearby. -/
theorem unit_of_naturals {Z F φ : ℂ → ℂ} {v₀ : ℂ}
    (hF : ∀ᶠ v in 𝓝 v₀, ∃ w, HasDerivAt F w v ∧ φ (F v) * w ^ 2 = 1)
    (hZ : ∀ᶠ v in 𝓝 v₀, ∃ D, HasDerivAt Z D (F v) ∧ D ^ 2 = φ (F v)) :
    AnalyticAt ℂ (Z ∘ F) v₀ ∧ ∀ᶠ v in 𝓝 v₀, deriv (Z ∘ F) v ^ 2 = 1 := by
  have hd : ∀ᶠ v in 𝓝 v₀, ∃ u, HasDerivAt (Z ∘ F) u v ∧ u ^ 2 = 1 := by
    filter_upwards [hF, hZ] with v ⟨w, hw, hφw⟩ ⟨D, hD, hD2⟩
    refine ⟨D * w, hD.comp v hw, ?_⟩
    rw [mul_pow, hD2, hφw]
  refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
  · filter_upwards [hd] with v ⟨u, hu, _hu2⟩
    exact hu.differentiableAt
  · filter_upwards [hd] with v ⟨u, hu, hu2⟩
    rw [hu.deriv, hu2]

/-- **A flow-box coordinate through a holomorphic map is analytic in charts** (L6(e), local AC of the
projected circles): if `G` is holomorphic near `y₀` and `G y₀` lies in a flow box `(B, Z)` of a
holomorphic `r`, then `w ↦ Z (G (φ_x⁻¹ w))` is analytic at `φ_x y₀`. -/
theorem analyticAt_flowCoord_comp [IsManifold 𝓘(ℂ) ω S₀] {r : S₀ → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {B : Set S₀} {Z : S₀ → ℂ} (hB : s26v_IsFlowBox r B Z) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {G : Y → S₀} {y₀ : Y}
    (hG : ∀ᶠ y in 𝓝 y₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (hGB : G y₀ ∈ B) (x : Y)
    (hx : y₀ ∈ (chartAt ℂ x).source) :
    AnalyticAt ℂ (fun w => Z (G ((chartAt ℂ x).symm w))) (chartAt ℂ x y₀) := by
  have hw₀ : chartAt ℂ x y₀ ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hx
  have hs : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x y₀)) (𝓝 y₀) := by
    have := ((chartAt ℂ x).continuousAt_symm hw₀).tendsto
    rwa [(chartAt ℂ x).left_inv hx] at this
  have hGc : ContinuousAt G y₀ := hG.self_of_nhds.continuousAt
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hs.eventually hG, hs.eventually (hGc.eventually (hB.1.mem_nhds hGB)),
    (chartAt ℂ x).open_target.mem_nhds hw₀] with w hGw hBw hwt
  set y := (chartAt ℂ x).symm w with hy
  set p := G y with hp
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨D, hD, -⟩ := flowBox_deriv_chart hr hB p ((chartAt ℂ p).map_source hpp)
    (by rw [(chartAt ℂ p).left_inv hpp]; exact hBw)
  have hk : DifferentiableAt ℂ (fun w' => chartAt ℂ p (G ((chartAt ℂ x).symm w'))) w :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hpp).comp w
        (hGw.comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hwt)))
  have hkc : ContinuousAt (fun w' => G ((chartAt ℂ x).symm w')) w :=
    hGw.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hwt)
  have hev : (fun w' => Z (G ((chartAt ℂ x).symm w'))) =ᶠ[𝓝 w]
      (fun u => Z ((chartAt ℂ p).symm u)) ∘ (fun w' => chartAt ℂ p (G ((chartAt ℂ x).symm w'))) := by
    filter_upwards [hkc.eventually ((chartAt ℂ p).open_source.mem_nhds hpp)] with w' hw'
    show Z (G ((chartAt ℂ x).symm w')) =
      Z ((chartAt ℂ p).symm (chartAt ℂ p (G ((chartAt ℂ x).symm w'))))
    rw [(chartAt ℂ p).left_inv hw']
  have hcomp : DifferentiableAt ℂ ((fun u => Z ((chartAt ℂ p).symm u)) ∘
      (fun w' => chartAt ℂ p (G ((chartAt ℂ x).symm w')))) w :=
    DifferentiableAt.comp w (by show DifferentiableAt ℂ _ (chartAt ℂ p p); exact hD.differentiableAt) hk
  exact hcomp.congr_of_eventuallyEq hev

/-- **Local absolute continuity of a flow coordinate along a curve** (L6(e), the local-AC hypothesis
of `transverse_ray`): if `φ_x ∘ F ∘ c` is absolutely continuous on `[c₀, d₀] ∋ θ₀` with `F ∘ c` in
the chart source there, and `G` is holomorphic near `F (c θ₀)` with `G (F (c θ₀))` in a flow box
`(B, Z)`, then `Z ∘ G ∘ F ∘ c` is absolutely continuous on a closed interval around `θ₀`. -/
theorem exists_locAC_flowCoord [IsManifold 𝓘(ℂ) ω S₀] {r : S₀ → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {B : Set S₀} {Z : S₀ → ℂ} (hB : s26v_IsFlowBox r B Z) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {G : Y → S₀} {F : ℂ → Y} {c : ℝ → ℂ}
    {θ₀ c₀ d₀ : ℝ} {x : Y} (hc₀ : c₀ < θ₀) (hd₀ : θ₀ < d₀)
    (hsrc : ∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source)
    (hAC : AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hG : ∀ᶠ y in 𝓝 (F (c θ₀)), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (hGB : G (F (c θ₀)) ∈ B) :
    ∃ c₁ d₁ : ℝ, c₁ < θ₀ ∧ θ₀ < d₁ ∧
      AbsolutelyContinuousOnInterval ((fun z => Z (G (F z))) ∘ c) c₁ d₁ := by
  have hx : F (c θ₀) ∈ (chartAt ℂ x).source := hsrc θ₀ ⟨hc₀.le, hd₀.le⟩
  refine exists_locAC_of_eventuallyEq hc₀ hd₀ hAC
    (analyticAt_flowCoord_comp hr hB hG hGB x hx) ?_
  filter_upwards [Icc_mem_nhds hc₀ hd₀] with θ hθ
  show Z (G (F (c θ))) = Z (G ((chartAt ℂ x).symm (chartAt ℂ x (F (c θ)))))
  rw [(chartAt ℂ x).left_inv (hsrc θ hθ)]

/-- **Limits of nearly vertical curves on `[0, 1]` are leaf paths** (the `[0, 1]` version of
`isLeafPath_of_tendsto`, for the reparametrised short circles): the limit, extended to `ℝ` by
`projIcc`, is a leaf path. -/
theorem isLeafPath_of_tendsto_Icc {q : S₀ → ℂ → ℂ} {γs : ℕ → C(Icc (0 : ℝ) 1, S₀)}
    {γ : C(Icc (0 : ℝ) 1, S₀)} (hlim : Tendsto γs atTop (𝓝 γ))
    (hbox : ∀ s : Icc (0 : ℝ) 1, ∃ (B : Set S₀) (Z : S₀ → ℂ), s26v_IsFlowBox q B Z ∧
      Convex ℝ (Z '' B) ∧ γ s ∈ B ∧ ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ n (a b : Icc (0 : ℝ) 1), a ≤ b → MapsTo (γs n) (Icc a b) B →
          |(Z (γs n b)).im - (Z (γs n a)).im| ≤ δ n) :
    IsLeafPath q (fun s => γ (projIcc 0 1 zero_le_one s)) := by
  intro s
  set s' := projIcc (0 : ℝ) 1 zero_le_one s with hs'
  obtain ⟨B, Z, hB, hconv, hsB, δ, hδ, hbound⟩ := hbox s'
  refine ⟨B, Z, hB, hconv, ?_⟩
  have hBo : IsOpen B := hB.1
  set ζ : S₀ → ℂ := fun x => -(Complex.I * Z x) with hζ
  have hre : ∀ x, (ζ x).re = (Z x).im := fun x => by simp [hζ]
  have hζc : ContinuousOn ζ B := (continuousOn_const.mul hB.2.1).neg
  have hbound' : ∀ n (a b : Icc (0 : ℝ) 1), a ≤ b → MapsTo (γs n) (Icc a b) B →
      |(ζ (γs n b)).re - (ζ (γs n a)).re| ≤ δ n := fun n a b hab hm => by
    rw [hre, hre]; exact hbound n a b hab hm
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
    (γ.continuous.continuousAt.eventually (hBo.mem_nhds hsB) : ∀ᶠ u in 𝓝 s', γ u ∈ B)
  have hsub : ∀ a b : Icc (0 : ℝ) 1, dist a s' < ε → dist b s' < ε → MapsTo γ (Icc a b) B :=
    fun a b ha hb r hr => hP (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at ha hb ⊢
      have h1 : (a : ℝ) ≤ r := hr.1
      have h2 : (r : ℝ) ≤ b := hr.2
      constructor <;> linarith [ha.1, hb.2])
  have hs's : dist s' s' < ε := by rw [dist_self]; exact hε
  filter_upwards [Metric.ball_mem_nhds s hε] with s'' hs''
  set t := projIcc (0 : ℝ) 1 zero_le_one s'' with ht
  have htd : dist t s' < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (Set.abs_projIcc_sub_projIcc zero_le_one).trans_lt (by rw [← Real.dist_eq]; exact hs'')
  refine ⟨hP htd, ?_⟩
  rcases le_total s' t with h | h
  · have := re_eq_of_tendsto_horizontal hBo hζc hlim hδ hbound' h (hsub s' t hs's htd)
    rwa [hre, hre] at this
  · have := re_eq_of_tendsto_horizontal hBo hζc hlim hδ hbound' h (hsub t s' htd hs's)
    rw [hre, hre] at this
    exact this.symm

/-- **Transverse constancy of the limit, upstairs** (L6(e)): for curves `γ_n → γ` in any space `X`
and a coordinate `Zc : X → ℂ` continuous on an open `W` (e.g. `Z ∘ compMapU` on the region over a
flow box), if the transverse displacements `|Δ Im Zc|` of `γ_n` on parameter intervals mapped into
`W` are `≤ δ_n → 0`, then `Im Zc ∘ γ` is constant on every parameter interval mapped into `W`. -/
theorem im_eq_of_tendsto {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    {Zc : X → ℂ} (hZc : ContinuousOn Zc W) {γs : ℕ → C(Icc (0 : ℝ) 1, X)} {γ : C(Icc (0 : ℝ) 1, X)}
    (hlim : Tendsto γs atTop (𝓝 γ)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n (a b : Icc (0 : ℝ) 1), a ≤ b → MapsTo (γs n) (Icc a b) W →
      |(Zc (γs n b)).im - (Zc (γs n a)).im| ≤ δ n)
    {s t : Icc (0 : ℝ) 1} (hst : s ≤ t) (hsub : MapsTo γ (Icc s t) W) :
    (Zc (γ t)).im = (Zc (γ s)).im := by
  set ζ : X → ℂ := fun x => -(Complex.I * Zc x) with hζ
  have hre : ∀ x, (ζ x).re = (Zc x).im := fun x => by simp [hζ]
  have hζc : ContinuousOn ζ W := (continuousOn_const.mul hZc).neg
  have := re_eq_of_tendsto_horizontal hW hζc hlim hδ (fun n a b hab hm => by
    rw [hre, hre]; exact hbound n a b hab hm) hst hsub
  rwa [hre, hre] at this
end Thurston
