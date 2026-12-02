module

public import Thurston.Cylinder.CompositePullback
public import Thurston.Cylinder.VIdentity
public import Thurston.PartialMap.IterateCovering
public import Thurston.Cylinder.LeafLoop
public import Thurston.Cylinder.DyadicDensity

@[expose] public section

/-! # Assembly over the ray: the relative marking (ANSWER Q0005)

For two pullback chains `M₀`, `M₁` over the same partial map `f` (the depth-`k` surfaces
`Y = σ^k X_0` and `Y_t = σ^k X_t`), the relative marking `R_k = φ_k^1 ∘ (φ_k^0)⁻¹ : Y → Y_t` is
conjugate to the downstairs relative marking `T = φ_0^1 ∘ (φ_0^0)⁻¹` by the composites:
`compMap M₁ k ∘ R_k = T ∘ compMap M₀ k`. On the regular locus `V` the composites are holomorphic
local homeomorphisms, so the stretch form of `T` in natural coordinates (`exists_marked_stretch`,
`mdifferentiableAt_teich_stretch`) transfers to `R_k`.

* `compMap_relMarking`.
* `exists_nhds_injOn_compMap`: the composite is locally injective and holomorphic on `V`.
* `exists_local_stretch_form_marked`: on `V`, the preferred-chart expression of `R_k⁻¹ ∘ e` has the
  local stretch form `N ∘ unstretch t ∘ g` (the `V` input of the area estimate).
* `exists_stretch_param`: downstairs rotated natural parameters at regular points with `f ∘ F ∘
  unstretch t` holomorphic (from `IsTeichmullerMap`, `mdifferentiableAt_teich_stretch`).
* `chartExpr_hasStrictDerivAt`: chart expressions of locally injective holomorphic maps have a
  nonzero strict derivative (input `P' ≠ 0`, `G' ≠ 0` of `exists_local_stretch_form`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] {f : SurfaceDynamics.LocalMap S}

/-- **The relative marking is conjugate to the downstairs one by the composites.** -/
theorem compMap_relMarking (M₀ M₁ : ℕ → MarkedStructure S) (k : ℕ) (y : (M₀ k).carrier) :
    compMap f M₁ k (((M₀ k).marking.symm.trans (M₁ k).marking) y) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) (compMap f M₀ k y) := by
  simp [compMap]


/-- **The composite is locally injective and holomorphic on its regular domain** (the regular locus
`V` of the depth-`k` surface). -/
theorem exists_nhds_injOn_compMap {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k) {u : (M k).carrier}
    (hu : u ∈ compDomain f A M k) :
    ∃ N ∈ nhds u, InjOn (compMap f M k) N ∧
      ∀ y ∈ N, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (compMap f M k) y := by
  have hloc : IsLocalHomeomorphOn (f.totalize^[k]) (f.iterateDomain k ∩ (f.totalize^[k]) ⁻¹' Aᶜ) :=
    f.isLocalHomeomorphOn_totalize_iterate hA
      (f.isCoveringMapOn_compl_singularValues.mono (compl_subset_compl.2 hsing)).isLocalHomeomorphOn
      k
  have hreg : IsOpen (f.iterateDomain k ∩ (f.totalize^[k]) ⁻¹' Aᶜ) :=
    (f.continuousOn_totalize_iterate hf k).isOpen_inter_preimage (f.isOpen_iterateDomain hf k)
      hAc.isOpen_compl
  obtain ⟨e, hxe, he⟩ := hloc _ hu
  set N := (M k).marking.symm ⁻¹' (e.source ∩ (f.iterateDomain k ∩ (f.totalize^[k]) ⁻¹' Aᶜ))
    with hN
  have hNo : IsOpen N := (e.open_source.inter hreg).preimage (M k).marking.symm.continuous
  refine ⟨N, hNo.mem_nhds ⟨hxe, hu⟩, fun a ha b hb hab => ?_,
    fun y hy => mdifferentiableAt_compMap hc y hy.2.1⟩
  have h1 : f.totalize^[k] ((M k).marking.symm a) = f.totalize^[k] ((M k).marking.symm b) :=
    (M 0).marking.injective hab
  rw [he] at h1
  exact (M k).marking.symm.injective (e.injOn ha.1 hb.1 h1)
section Charts

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Chart expressions of locally injective holomorphic maps** have a nonzero strict derivative:
if `h` is holomorphic and injective on a neighbourhood `N` of `y`, then
`P = φ_{h y} ∘ h ∘ φ_y⁻¹` has `HasStrictDerivAt P (deriv P w₀) w₀` with `deriv P w₀ ≠ 0`,
`w₀ = φ_y y`. -/
theorem chartExpr_hasStrictDerivAt {h : Y → X} {y : Y} {N : Set Y} (hN : N ∈ nhds y)
    (hhol : ∀ y' ∈ N, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y') (hinj : InjOn h N) :
    HasStrictDerivAt (fun w => chartAt ℂ (h y) (h ((chartAt ℂ y).symm w)))
        (deriv (fun w => chartAt ℂ (h y) (h ((chartAt ℂ y).symm w))) (chartAt ℂ y y))
        (chartAt ℂ y y) ∧
      deriv (fun w => chartAt ℂ (h y) (h ((chartAt ℂ y).symm w))) (chartAt ℂ y y) ≠ 0 := by
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hw₀ : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hsymm : Tendsto (chartAt ℂ y).symm (nhds (chartAt ℂ y y)) (nhds y) := by
    have := ((chartAt ℂ y).continuousAt_symm hw₀).tendsto
    rwa [(chartAt ℂ y).left_inv hyy] at this
  have hhc : ContinuousAt h y := (hhol y (mem_of_mem_nhds hN)).continuousAt
  have hsrc : h ⁻¹' (chartAt ℂ (h y)).source ∈ nhds y :=
    hhc.preimage_mem_nhds ((chartAt ℂ (h y)).open_source.mem_nhds (mem_chart_source ℂ (h y)))
  -- the good neighbourhood of `w₀`
  have hev : ∀ᶠ w in nhds (chartAt ℂ y y), w ∈ (chartAt ℂ y).target ∧
      (chartAt ℂ y).symm w ∈ N ∧ (chartAt ℂ y).symm w ∈ h ⁻¹' (chartAt ℂ (h y)).source :=
    (show ∀ᶠ w in nhds (chartAt ℂ y y), w ∈ (chartAt ℂ y).target from
      (chartAt ℂ y).open_target.mem_nhds hw₀).and ((hsymm.eventually hN).and (hsymm.eventually hsrc))
  refine hasStrictDerivAt_deriv_ne_zero_of_injOn ?_ ⟨_, hev, ?_⟩
  · filter_upwards [hev] with w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (chartAt ℂ (h y) ∘ h ∘ (chartAt ℂ y).symm) w :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (h y)) hw.2.2).comp w
        ((hhol _ hw.2.1).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hw.1))
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  · intro a ha b hb hab
    have h1 : h ((chartAt ℂ y).symm a) = h ((chartAt ℂ y).symm b) :=
      (chartAt ℂ (h y)).injOn ha.2.2 hb.2.2 hab
    have h2 := hinj ha.2.1 hb.2.1 h1
    exact (chartAt ℂ y).symm.injOn ha.1 hb.1 h2

end Charts

/-- The relative marking maps the regular domain of one chain to that of the other. -/
theorem relMarking_mem_compDomain {A : Set S} {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ}
    {y : (M₀ k).carrier} (hy : y ∈ compDomain f A M₀ k) :
    ((M₀ k).marking.symm.trans (M₁ k).marking) y ∈ compDomain f A M₁ k := by
  unfold compDomain at hy ⊢
  simp only [Set.mem_preimage, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]; exact hy

/-- **The local stretch form of the inverse-marked annulus on `V`** (the `V` input of the area
estimate). Let `y = R_k⁻¹(e z)` lie in the regular domain, and let `F` be a natural parameter of
the downstairs surface at `p = compMap^0 y` (holomorphic and injective near `v₀ = unstretch t u₀`)
with `T ∘ F ∘ unstretch t` holomorphic near `u₀` (`mdifferentiableAt_teich_stretch`). Then near `z`
the preferred-chart expression of `R_k⁻¹ ∘ e` is `N ∘ unstretch t ∘ g` with `N`, `g` holomorphic
at the relevant points. -/
theorem exists_local_stretch_form_marked {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {t : ℝ} {e : ℂ → (M₁ k).carrier} {z : ℂ}
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    {F : ℂ → (M₀ 0).carrier} {v₀ u₀ : ℂ} (hv : unstretch t u₀ = v₀)
    (hFp : F v₀ = compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    {U : Set ℂ} (hU : U ∈ nhds v₀) (hFinj : InjOn F U)
    (hFhol : ∀ v ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v) {U' : Set ℂ} (hU' : U' ∈ nhds u₀)
    (hGhol : ∀ u ∈ U', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (((M₀ 0).marking.symm.trans (M₁ 0).marking) ∘ F ∘ unstretch t) u) :
    ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧
      DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z := by
  set R := (M₀ k).marking.symm.trans (M₁ k).marking with hR
  set T := (M₀ 0).marking.symm.trans (M₁ 0).marking with hT
  set C₀ := compMap f M₀ k with hC₀
  set C₁ := compMap f M₁ k with hC₁
  set y := R.symm (e z) with hydef
  set p := C₀ y with hp
  set p' := T p with hp'
  have hrel : ∀ x, C₁ x = T (C₀ (R.symm x)) := fun x => by
    have := compMap_relMarking (f := f) M₀ M₁ k (R.symm x)
    rwa [Homeomorph.apply_symm_apply] at this
  have hez : e z = R y := (R.apply_symm_apply (e z)).symm
  -- the composite `C₁` at `e z`
  have hC₁d : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C₁ (e z) := by
    have hmem := relMarking_mem_compDomain (f := f) (A := A) (M₁ := M₁) hy
    rw [← hez] at hmem
    exact mdifferentiableAt_compMap hc₁ (e z) hmem.1
  have hC₁e : C₁ (e z) = p' := by rw [hrel]
  have hec : ContinuousAt e z := he.continuousAt
  have hEm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C₁ ∘ e) z := hC₁d.comp z he
  have hp's : C₁ (e z) ∈ (chartAt ℂ p').source := by rw [hC₁e]; exact mem_chart_source ℂ p'
  -- planar data
  set Φ : ℂ → ℂ := fun z' => chartAt ℂ y (R.symm (e z')) with hΦ
  set P : ℂ → ℂ := fun w => chartAt ℂ p (C₀ ((chartAt ℂ y).symm w)) with hPdef
  set Tinv : ℂ → ℂ := fun w => chartAt ℂ p (T.symm ((chartAt ℂ p').symm w)) with hTinv
  set E : ℂ → ℂ := fun z' => chartAt ℂ p' (C₁ (e z')) with hEdef
  set Gp : ℂ → ℂ := fun u => chartAt ℂ p' (T (F (unstretch t u))) with hGp
  set Fp : ℂ → ℂ := fun v => chartAt ℂ p (F v) with hFpdef
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hRc : ContinuousAt (fun z' => R.symm (e z')) z := R.symm.continuous.continuousAt.comp hec
  have hΦc : ContinuousAt Φ z := ((chartAt ℂ y).continuousAt (by rw [hydef] at hyy ⊢; exact hyy)).comp hRc
  -- `P` has a nonzero strict derivative at `Φ z`
  obtain ⟨Nb, hNb, hinjC, hholC⟩ := exists_nhds_injOn_compMap hf hAc hsing hA hc₀ hy
  obtain ⟨hPs, hP'⟩ := chartExpr_hasStrictDerivAt (h := C₀) hNb hholC hinjC
  have hΦz : Φ z = chartAt ℂ y y := rfl
  -- `G` has a nonzero strict derivative at `u₀`
  have hGc : ContinuousAt (T ∘ F ∘ unstretch t) u₀ := (hGhol u₀ (mem_of_mem_nhds hU')).continuousAt
  have hGu₀ : (T ∘ F ∘ unstretch t) u₀ = p' := by
    show T (F (unstretch t u₀)) = p'; rw [hv, hFp]
  have hGsrc : ∀ᶠ u in nhds u₀, (T ∘ F ∘ unstretch t) u ∈ (chartAt ℂ p').source :=
    hGc.eventually ((chartAt ℂ p').open_source.mem_nhds (by rw [hGu₀]; exact mem_chart_source ℂ p'))
  have hus : Tendsto (unstretch t) (nhds u₀) (nhds v₀) := by
    have : Tendsto (unstretch t) (nhds u₀) (nhds (unstretch t u₀)) :=
      (continuous_unstretch t).continuousAt
    rwa [hv] at this
  have hGs := hasStrictDerivAt_deriv_ne_zero_of_injOn (P := Gp) (w := u₀)
    (by
      filter_upwards [hGsrc, hU'] with u hu hu'
      exact mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p') hu).comp u (hGhol u hu')))
    ⟨_, (hus.eventually hU).and hGsrc, fun a ha b hb hab => by
      have h1 : T (F (unstretch t a)) = T (F (unstretch t b)) :=
        (chartAt ℂ p').injOn ha.2 hb.2 hab
      have h2 := hFinj ha.1 hb.1 (T.injective h1)
      have hinv : ∀ c, unstretch (-t) (unstretch t c) = c := fun c => by
        have := unstretch_unstretch_neg (-t) c; rwa [neg_neg] at this
      rw [← hinv a, h2, hinv b]⟩
  -- `E` is differentiable at `z`
  have hEd : DifferentiableAt ℂ E z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p') hp's).comp z hEm)
  -- `F` is differentiable at `unstretch t u₀`
  have hFd : DifferentiableAt ℂ Fp (unstretch t u₀) := by
    rw [hv]
    have hps : F v₀ ∈ (chartAt ℂ p).source := by rw [hFp]; exact mem_chart_source ℂ p
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hps).comp v₀ (hFhol v₀ (mem_of_mem_nhds hU)))
  have hEz : E z = Gp u₀ := by
    show chartAt ℂ p' (C₁ (e z)) = chartAt ℂ p' (T (F (unstretch t u₀)))
    rw [hC₁e, hv, hFp]
  -- the conjugation in charts
  have hR1 : P ∘ Φ =ᶠ[nhds z] Tinv ∘ E := by
    filter_upwards [hRc.eventually ((chartAt ℂ y).open_source.mem_nhds hyy),
      hEm.continuousAt.eventually ((chartAt ℂ p').open_source.mem_nhds hp's)] with z' h1 h2
    show chartAt ℂ p (C₀ ((chartAt ℂ y).symm (chartAt ℂ y (R.symm (e z'))))) =
      chartAt ℂ p (T.symm ((chartAt ℂ p').symm (chartAt ℂ p' (C₁ (e z')))))
    have h2' : C₁ (e z') ∈ (chartAt ℂ p').source := h2
    rw [(chartAt ℂ y).left_inv h1, (chartAt ℂ p').left_inv h2', hrel, Homeomorph.symm_apply_apply]
  have hR2 : Tinv ∘ Gp =ᶠ[nhds u₀] Fp ∘ unstretch t := by
    filter_upwards [hGsrc] with u hu
    show chartAt ℂ p (T.symm ((chartAt ℂ p').symm (chartAt ℂ p' (T (F (unstretch t u)))))) =
      chartAt ℂ p (F (unstretch t u))
    have hu' : T (F (unstretch t u)) ∈ (chartAt ℂ p').source := hu
    rw [(chartAt ℂ p').left_inv hu', Homeomorph.symm_apply_apply]
  exact exists_local_stretch_form hΦc (hΦz ▸ hPs) hP' hGs.1 hGs.2 hEd hFd hEz hR1 hR2


section Stretch

open LiZhongQC Complex

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) ω S₀]
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]

/-- **Downstairs stretch parameters at regular points** (ray interface, ANSWER Q0005). For a
Teichmüller map `f` of `q` with `K = e^{2t}` and a regular point `p`, the rotated natural parameter
`F(v) = Z⁻¹(Z p + i v)` of a flow box at `p` is holomorphic and injective near `0`, `F 0 = p`, and
`f ∘ F ∘ unstretch t` is holomorphic near `0` (`mdifferentiableAt_teich_stretch` at every nearby
point). These are the downstairs hypotheses of `exists_local_stretch_form_marked`. -/
theorem exists_stretch_param {f : S₀ ≃ₜ S₁} {q : S₀ → ℂ → ℂ} {q' : S₁ → ℂ → ℂ} {k t : ℝ}
    (hq : IsHolQuadDiff q) (hf : IsTeichmullerMap f q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) {p : S₀} (hp : q p (chartAt ℂ p p) ≠ 0) :
    ∃ F : ℂ → S₀, F 0 = p ∧
      (∃ w : ℂ, HasDerivAt (fun v => chartAt ℂ p (F v)) w 0 ∧ q p (chartAt ℂ p p) * w ^ 2 = -1) ∧
      (∀ᶠ v in nhds (0 : ℂ), F v ∈ (chartAt ℂ p).source ∧ ∃ w : ℂ,
        HasDerivAt (fun v' => chartAt ℂ p (F v')) w v ∧ q p (chartAt ℂ p (F v)) * w ^ 2 = -1) ∧
      ∃ U ∈ nhds (0 : ℂ), InjOn F U ∧
      (∀ v ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v) ∧ ∃ U' ∈ nhds (0 : ℂ),
        ∀ u ∈ U', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ F ∘ unstretch t) u := by
  classical
  have : Nonempty S₀ := ⟨p⟩
  obtain ⟨B, Z, ρ, hpB, -, hρ, hB, himg⟩ := exists_ball_flowBox hq hp (univ_mem : univ ∈ nhds p)
  set G := Function.invFunOn Z B with hG
  set F : ℂ → S₀ := fun v => G (Z p + I * v) with hF
  set U : Set ℂ := Metric.ball 0 ρ with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hmemB : ∀ v ∈ U, Z p + I * v ∈ Z '' B := fun v hv => by
    rw [himg, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, one_mul]
    simpa [hU] using hv
  -- naturality of `G` along the rotated line
  have hnatG : ∀ v ∈ U, s26v_a_IsNatAt q G (Z p + I * v) := fun v hv =>
    s26v_a_natAt_flowBox_inv hq hB (hmemB v hv)
  have haff : ∀ v, HasDerivAt (fun v' : ℂ => Z p + I * v') I v := fun v => by
    simpa using ((hasDerivAt_id v).const_mul I).const_add (Z p)
  have hFc : ∀ v ∈ U, ContinuousAt F v := fun v hv =>
    ContinuousAt.comp (f := fun v' => Z p + I * v') (hnatG v hv).1 (haff v).continuousAt
  have hFmd : ∀ v ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v := fun v hv =>
    (natAt_mdifferentiable_unit hq (hnatG v hv)).1.comp v
      (haff v).differentiableAt.mdifferentiableAt
  have hF0 : F 0 = p := by
    show G (Z p + I * 0) = p
    rw [mul_zero, add_zero]
    exact hB.2.2.1 (Function.invFunOn_mem ⟨p, hpB, rfl⟩) hpB (Function.invFunOn_eq ⟨p, hpB, rfl⟩)
  have hFinj : InjOn F U := fun a ha b hb hab => by
    have h1 : Z (G (Z p + I * a)) = Z p + I * a := Function.invFunOn_eq (hmemB a ha)
    have h2 : Z (G (Z p + I * b)) = Z p + I * b := Function.invFunOn_eq (hmemB b hb)
    have : Z p + I * a = Z p + I * b := by rw [← h1, ← h2]; exact congrArg Z hab
    have hI : I ≠ 0 := I_ne_zero
    exact mul_left_cancel₀ hI (add_left_cancel this)
  have hnat0 : ∃ w : ℂ, HasDerivAt (fun v => chartAt ℂ p (F v)) w 0 ∧
      q p (chartAt ℂ p p) * w ^ 2 = -1 := by
    have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hρ
    have hs : G (Z p + I * 0) ∈ (chartAt ℂ p).source := by
      rw [show G (Z p + I * 0) = p from hF0]; exact mem_chart_source ℂ p
    obtain ⟨w, hw, hqw⟩ := s26v_a_natAt_chart hq (hnatG 0 h0U) p hs
    refine ⟨w * I, HasDerivAt.comp (h₂ := fun s => chartAt ℂ p (G s)) 0 hw (haff 0), ?_⟩
    rw [show G (Z p + I * 0) = p from hF0] at hqw
    rw [mul_pow, I_sq]
    linear_combination (-1 : ℂ) * hqw
  have hnatE : ∀ᶠ v in nhds (0 : ℂ), F v ∈ (chartAt ℂ p).source ∧ ∃ w : ℂ,
      HasDerivAt (fun v' => chartAt ℂ p (F v')) w v ∧ q p (chartAt ℂ p (F v)) * w ^ 2 = -1 := by
    have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hρ
    have hF0s : F 0 ∈ (chartAt ℂ p).source := by rw [hF0]; exact mem_chart_source ℂ p
    filter_upwards [hUo.mem_nhds h0U,
      (hFc 0 h0U).eventually ((chartAt ℂ p).open_source.mem_nhds hF0s)] with v hv hs
    refine ⟨hs, ?_⟩
    obtain ⟨w, hw, hqw⟩ := s26v_a_natAt_chart hq (hnatG v hv) p hs
    refine ⟨w * I, HasDerivAt.comp (h₂ := fun s => chartAt ℂ p (G s)) v hw (haff v), ?_⟩
    rw [mul_pow, I_sq]
    linear_combination (-1 : ℂ) * hqw
  refine ⟨F, hF0, hnat0, hnatE, U, hUo.mem_nhds (Metric.mem_ball_self hρ), hFinj, hFmd,
    unstretch t ⁻¹' U, (hUo.preimage (continuous_unstretch t)).mem_nhds
      (by
        show unstretch t 0 ∈ U
        rw [show unstretch t 0 = 0 from Complex.ext (by simp) (by simp)]
        exact Metric.mem_ball_self hρ), fun u hu => ?_⟩
  set v := unstretch t u with hv
  have hvU : v ∈ U := hu
  -- chart expressions at points near `v`, in the chart at `F v`
  have hev : ∀ᶠ v' in nhds v, v' ∈ U ∧ F v' ∈ (chartAt ℂ (F v)).source :=
    (show ∀ᶠ v' in nhds v, v' ∈ U from hUo.mem_nhds hvU).and ((hFc v hvU).eventually
      ((chartAt ℂ (F v)).open_source.mem_nhds (mem_chart_source ℂ (F v))))
  have hderiv : ∀ v', v' ∈ U → F v' ∈ (chartAt ℂ (F v)).source → ∃ w : ℂ,
      HasDerivAt (fun v'' => chartAt ℂ (F v) (F v'')) (w * I) v' ∧
        q (F v) (chartAt ℂ (F v) (F v')) * w ^ 2 = 1 := fun v' hv' hs => by
    obtain ⟨w, hw, hqw⟩ := s26v_a_natAt_chart hq (hnatG v' hv') (F v) hs
    exact ⟨w, HasDerivAt.comp (h₂ := fun s => chartAt ℂ (F v) (G s)) v' hw (haff v'), hqw⟩
  have hψ : AnalyticAt ℂ (fun v' => chartAt ℂ (F v) (F v')) v := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [hev] with v' hv'
    obtain ⟨w, hw, -⟩ := hderiv v' hv'.1 hv'.2
    exact hw.differentiableAt
  have hnat : ∀ᶠ v' in nhds v, q (F v) (chartAt ℂ (F v) (F v')) *
      deriv (fun v'' => chartAt ℂ (F v) (F v'')) v' ^ 2 = -1 := by
    filter_upwards [hev] with v' hv'
    obtain ⟨w, hw, hqw⟩ := hderiv v' hv'.1 hv'.2
    rw [hw.deriv, mul_pow, I_sq]
    linear_combination (-1 : ℂ) * hqw
  exact mdifferentiableAt_teich_stretch hf hK (hFc v hvU) hψ hnat

end Stretch

/-- **The `V` input from the ray interface.** Let the downstairs relative marking `T` restrict to a
Teichmüller map `T_U : U₀ ≃ₜ U₁` of `q` between open subsurfaces (the punctured surfaces) with
`K = e^{2t}`. If `y = R_k⁻¹(e z)` lies in the regular domain and `compMap^0 y = ↑p` for a regular
point `p ∈ U₀` of `q`, then near `z` the preferred-chart expression of `R_k⁻¹ ∘ e` has the local
stretch form. -/
theorem exists_local_stretch_form_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {e : ℂ → (M₁ k).carrier} {z : ℂ} (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    {p : U₀} (hpy : (p : (M₀ 0).carrier) =
      compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    (hreg : q p (chartAt ℂ p p) ≠ 0) :
    ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧
      DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z := by
  obtain ⟨FU, hF0, -, -, U, hU, hinj, hhol, U', hU', hGhol⟩ := exists_stretch_param hq hT hK hreg
  have hval₀ : ∀ x : U₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₀ → (M₀ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hval₁ : ∀ x : U₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₁ → (M₁ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hus0 : unstretch t 0 = 0 := Complex.ext (by simp) (by simp)
  refine exists_local_stretch_form_marked hf hAc hsing hA hc₀ hc₁ he hy (F := fun v => (FU v : _))
    (v₀ := 0) (u₀ := 0) hus0 (by rw [hF0]; exact hpy) hU
    (fun a ha b hb hab => hinj ha hb (Subtype.ext hab)) (fun v hv => (hval₀ _).comp v (hhol v hv))
    hU' fun u hu => ?_
  have hcomp : (((M₀ 0).marking.symm.trans (M₁ 0).marking) ∘ (fun v => (FU v : _)) ∘ unstretch t) =
      (Subtype.val : U₁ → (M₁ 0).carrier) ∘ (TU ∘ FU ∘ unstretch t) := by
    funext v; simp only [Function.comp]; exact (hTU _).symm
  rw [hcomp]
  exact (hval₁ _).comp u (hGhol u hu)

/-- **The marked local stretch form with the derivative of `N`** (step L6(d)): as
`exists_local_stretch_form_marked`, with `N' = P'⁻¹ w` for `w` the chart derivative of `F` at `v₀`. -/
theorem exists_local_stretch_form_marked_deriv {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {t : ℝ} {e : ℂ → (M₁ k).carrier} {z : ℂ}
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    {F : ℂ → (M₀ 0).carrier} {v₀ u₀ : ℂ} (hv : unstretch t u₀ = v₀)
    (hFp : F v₀ = compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    {U : Set ℂ} (hU : U ∈ nhds v₀) (hFinj : InjOn F U)
    (hFhol : ∀ v ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v) {U' : Set ℂ} (hU' : U' ∈ nhds u₀)
    (hGhol : ∀ u ∈ U', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (((M₀ 0).marking.symm.trans (M₁ 0).marking) ∘ F ∘ unstretch t) u)
    {w : ℂ} (hFw : HasDerivAt (fun v => chartAt ℂ (F v₀) (F v)) w v₀) :
    ∃ N g : ℂ → ℂ,
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧
      HasDerivAt N ((deriv (fun w' => chartAt ℂ
          (compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
          (compMap f M₀ k ((chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))).symm
            w')))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))))⁻¹ * w)
        (unstretch t (g z)) ∧ DifferentiableAt ℂ g z ∧
      (fun w' => chartAt ℂ (compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
          (compMap f M₀ k ((chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))).symm
            w'))) ∘
        (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        (fun v => chartAt ℂ (compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
          (F v)) ∘ unstretch t ∘ g ∧ g z = u₀ := by
  set R := (M₀ k).marking.symm.trans (M₁ k).marking with hR
  set T := (M₀ 0).marking.symm.trans (M₁ 0).marking with hT
  set C₀ := compMap f M₀ k with hC₀
  set C₁ := compMap f M₁ k with hC₁
  set y := R.symm (e z) with hydef
  set p := C₀ y with hp
  set p' := T p with hp'
  have hrel : ∀ x, C₁ x = T (C₀ (R.symm x)) := fun x => by
    have := compMap_relMarking (f := f) M₀ M₁ k (R.symm x)
    rwa [Homeomorph.apply_symm_apply] at this
  have hez : e z = R y := (R.apply_symm_apply (e z)).symm
  -- the composite `C₁` at `e z`
  have hC₁d : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C₁ (e z) := by
    have hmem := relMarking_mem_compDomain (f := f) (A := A) (M₁ := M₁) hy
    rw [← hez] at hmem
    exact mdifferentiableAt_compMap hc₁ (e z) hmem.1
  have hC₁e : C₁ (e z) = p' := by rw [hrel]
  have hec : ContinuousAt e z := he.continuousAt
  have hEm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C₁ ∘ e) z := hC₁d.comp z he
  have hp's : C₁ (e z) ∈ (chartAt ℂ p').source := by rw [hC₁e]; exact mem_chart_source ℂ p'
  -- planar data
  set Φ : ℂ → ℂ := fun z' => chartAt ℂ y (R.symm (e z')) with hΦ
  set P : ℂ → ℂ := fun w => chartAt ℂ p (C₀ ((chartAt ℂ y).symm w)) with hPdef
  set Tinv : ℂ → ℂ := fun w => chartAt ℂ p (T.symm ((chartAt ℂ p').symm w)) with hTinv
  set E : ℂ → ℂ := fun z' => chartAt ℂ p' (C₁ (e z')) with hEdef
  set Gp : ℂ → ℂ := fun u => chartAt ℂ p' (T (F (unstretch t u))) with hGp
  set Fp : ℂ → ℂ := fun v => chartAt ℂ p (F v) with hFpdef
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hRc : ContinuousAt (fun z' => R.symm (e z')) z := R.symm.continuous.continuousAt.comp hec
  have hΦc : ContinuousAt Φ z := ((chartAt ℂ y).continuousAt (by rw [hydef] at hyy ⊢; exact hyy)).comp hRc
  -- `P` has a nonzero strict derivative at `Φ z`
  obtain ⟨Nb, hNb, hinjC, hholC⟩ := exists_nhds_injOn_compMap hf hAc hsing hA hc₀ hy
  obtain ⟨hPs, hP'⟩ := chartExpr_hasStrictDerivAt (h := C₀) hNb hholC hinjC
  have hΦz : Φ z = chartAt ℂ y y := rfl
  -- `G` has a nonzero strict derivative at `u₀`
  have hGc : ContinuousAt (T ∘ F ∘ unstretch t) u₀ := (hGhol u₀ (mem_of_mem_nhds hU')).continuousAt
  have hGu₀ : (T ∘ F ∘ unstretch t) u₀ = p' := by
    show T (F (unstretch t u₀)) = p'; rw [hv, hFp]
  have hGsrc : ∀ᶠ u in nhds u₀, (T ∘ F ∘ unstretch t) u ∈ (chartAt ℂ p').source :=
    hGc.eventually ((chartAt ℂ p').open_source.mem_nhds (by rw [hGu₀]; exact mem_chart_source ℂ p'))
  have hus : Tendsto (unstretch t) (nhds u₀) (nhds v₀) := by
    have : Tendsto (unstretch t) (nhds u₀) (nhds (unstretch t u₀)) :=
      (continuous_unstretch t).continuousAt
    rwa [hv] at this
  have hGs := hasStrictDerivAt_deriv_ne_zero_of_injOn (P := Gp) (w := u₀)
    (by
      filter_upwards [hGsrc, hU'] with u hu hu'
      exact mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p') hu).comp u (hGhol u hu')))
    ⟨_, (hus.eventually hU).and hGsrc, fun a ha b hb hab => by
      have h1 : T (F (unstretch t a)) = T (F (unstretch t b)) :=
        (chartAt ℂ p').injOn ha.2 hb.2 hab
      have h2 := hFinj ha.1 hb.1 (T.injective h1)
      have hinv : ∀ c, unstretch (-t) (unstretch t c) = c := fun c => by
        have := unstretch_unstretch_neg (-t) c; rwa [neg_neg] at this
      rw [← hinv a, h2, hinv b]⟩
  -- `E` is differentiable at `z`
  have hEd : DifferentiableAt ℂ E z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p') hp's).comp z hEm)
  -- `F` is differentiable at `unstretch t u₀`
  have hFd : DifferentiableAt ℂ Fp (unstretch t u₀) := by
    rw [hv]
    have hps : F v₀ ∈ (chartAt ℂ p).source := by rw [hFp]; exact mem_chart_source ℂ p
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hps).comp v₀ (hFhol v₀ (mem_of_mem_nhds hU)))
  have hEz : E z = Gp u₀ := by
    show chartAt ℂ p' (C₁ (e z)) = chartAt ℂ p' (T (F (unstretch t u₀)))
    rw [hC₁e, hv, hFp]
  -- the conjugation in charts
  have hR1 : P ∘ Φ =ᶠ[nhds z] Tinv ∘ E := by
    filter_upwards [hRc.eventually ((chartAt ℂ y).open_source.mem_nhds hyy),
      hEm.continuousAt.eventually ((chartAt ℂ p').open_source.mem_nhds hp's)] with z' h1 h2
    show chartAt ℂ p (C₀ ((chartAt ℂ y).symm (chartAt ℂ y (R.symm (e z'))))) =
      chartAt ℂ p (T.symm ((chartAt ℂ p').symm (chartAt ℂ p' (C₁ (e z')))))
    have h2' : C₁ (e z') ∈ (chartAt ℂ p').source := h2
    rw [(chartAt ℂ y).left_inv h1, (chartAt ℂ p').left_inv h2', hrel, Homeomorph.symm_apply_apply]
  have hR2 : Tinv ∘ Gp =ᶠ[nhds u₀] Fp ∘ unstretch t := by
    filter_upwards [hGsrc] with u hu
    show chartAt ℂ p (T.symm ((chartAt ℂ p').symm (chartAt ℂ p' (T (F (unstretch t u)))))) =
      chartAt ℂ p (F (unstretch t u))
    have hu' : T (F (unstretch t u)) ∈ (chartAt ℂ p').source := hu
    rw [(chartAt ℂ p').left_inv hu', Homeomorph.symm_apply_apply]
  have hFw' : HasDerivAt Fp w (unstretch t u₀) := by
    rw [hv]
    have h := hFw
    rw [hFp] at h
    exact h
  exact exists_local_stretch_form_deriv hΦc (hΦz ▸ hPs) hP' hGs.1 hGs.2 hEd hFw' hEz hR1 hR2


/-- **The ray's local stretch form with naturality** (step L6(d)): as
`exists_local_stretch_form_ray`, with `N' = P'⁻¹ w` and `|q_p(φ_p p)| |w|² = 1` (`w` the derivative of the
downstairs rotated natural parameter). -/
theorem exists_local_stretch_form_ray_nat {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {e : ℂ → (M₁ k).carrier} {z : ℂ} (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hy : ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z) ∈ compDomain f A M₀ k)
    {p : U₀} (hpy : (p : (M₀ 0).carrier) =
      compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
    (hreg : q p (chartAt ℂ p p) ≠ 0) :
    ∃ (w : ℂ) (N g : ℂ → ℂ),
      (fun z' => chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
          (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z'))) =ᶠ[nhds z]
        N ∘ unstretch t ∘ g ∧
      HasDerivAt N ((deriv (fun w' => chartAt ℂ
          (compMap f M₀ k (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)))
          (compMap f M₀ k ((chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))).symm
            w')))
          (chartAt ℂ (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))
            (((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z))))⁻¹ * w)
        (unstretch t (g z)) ∧ DifferentiableAt ℂ g z ∧ ‖q p (chartAt ℂ p p)‖ * ‖w‖ ^ 2 = 1 := by
  obtain ⟨FU, hF0, ⟨w, hw, hqw⟩, -, U, hU, hinj, hhol, U', hU', hGhol⟩ :=
    exists_stretch_param hq hT hK hreg
  have hval₀ : ∀ x : U₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₀ → (M₀ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hval₁ : ∀ x : U₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U₁ → (M₁ 0).carrier) x :=
    fun _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hus0 : unstretch t 0 = 0 := Complex.ext (by simp) (by simp)
  have hFw : HasDerivAt (fun v => chartAt ℂ ((FU 0 : U₀) : (M₀ 0).carrier) (FU v : (M₀ 0).carrier))
      w 0 := by
    rw [hF0]; exact hw
  obtain ⟨N, g, h1, h2, h3, -, -⟩ := exists_local_stretch_form_marked_deriv hf hAc hsing hA hc₀ hc₁ he hy
    (F := fun v => (FU v : _)) (v₀ := 0) (u₀ := 0) hus0 (by rw [hF0]; exact hpy) hU
    (fun a ha b hb hab => hinj ha hb (Subtype.ext hab)) (fun v hv => (hval₀ _).comp v (hhol v hv))
    hU' (fun u hu => by
      have hcomp : (((M₀ 0).marking.symm.trans (M₁ 0).marking) ∘ (fun v => (FU v : _)) ∘
          unstretch t) = (Subtype.val : U₁ → (M₁ 0).carrier) ∘ (TU ∘ FU ∘ unstretch t) := by
        funext v; simp only [Function.comp]; exact (hTU _).symm
      rw [hcomp]
      exact (hval₁ _).comp u (hGhol u hu)) hFw
  refine ⟨w, N, g, h1, h2, h3, ?_⟩
  rw [← norm_pow, ← norm_mul, hqw, norm_neg, norm_one]
end Thurston
