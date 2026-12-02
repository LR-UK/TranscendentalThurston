module

public import LiZhongQC.Ch02.S13_Representation

@[expose] public section

/-! # Donor material for disc-normalised Beltrami solutions

Declarations copied from the Li–Zhong archive `reference/archives/LiZhongQC-83cec765-source.zip`
(modules not ported to `Donor/LiZhong`), with names and proofs unchanged. They are placed in the
namespace `Thurston.MS.LZ` (instead of `LiZhongQC`) so that a later port of the source modules
cannot clash; `LiZhongQC` is opened. Sources (file, first line of the declaration):

* `LiZhongQC/Ch05/S21_UniversalTeichmuller.lean`: `normalizedSolution` l.33, `isOpen_lowerHalf` l.1539.
* `LiZhongQC/Ch04/S17_BoundaryValues.lean`: `HasQCExtensionH` l.38, `b4_ext_tendsto_cocompact` l.47,
  `b4_ext_coe_eq_of_real` l.68, `b4_qs_extension` l.96, `b4_mono_not_cyclicStrictMono_of_strictAnti`
  l.106, `b4_qs_monotone` l.120, `b4_rat_affine_conformal` l.179, `b4_rat_affine_comp` l.191.
* `LiZhongQC/Ch06/S22_RiemannSurfaces.lean`: `s35a_x_isConformalOnto_cayleyInv` l.4114.
* `LiZhongQC/Ch06/S23_QCOnSurfaces.lean`: `s23_deriv_ne_zero` l.94, `s23_wirtinger_comp_left` l.116,
  `s23_wirtinger_comp_right` l.135, `s23_dilatation_comp_left` l.154, `s23_dilatation_comp_right`
  l.162, `s23_c2_ae_pullback` l.578.
* `LiZhongQC/Ch06/S24_QuasiFuchsian.lean`: `k24_ae_of_halves` l.57.
* `LiZhongQC/Ch07/S27_TeichmullerExistence.lean`: `s27u_symExt` l.2983, `s27u_fSym` l.2988,
  `s27u_b_s_conj_preimage_upperHalf` l.3241, `s27u_b_s_beltrami` l.3248, `s27u_sym_spec` l.3310,
  `s27u_b_dilatation_conj` l.3328, `s27u_b_s_symm_conj` l.3344, `s27u_b_s_conj_comm` l.3361,
  `s27u_b_s_not_swap` l.3390, `s27u_b_s_image_upperHalf` l.3438, `s27u_fSym_upperHalf` l.3505,
  `s27v_dmap` l.5002, `s27v_dinv` l.5005, `s27v_discCoeff` l.5009, `s27v_dmap_mem` l.5012,
  `s27v_dinv_dmap` l.5018, `s27v_dinv_conformal` l.5022, `s27v_b_isHomeoExtension_of_homeomorph`
  l.5175, `s27v_b_dmap_conformal` l.5185, `s27v_b_dmap_dinv` l.5194, `s27v_b_hasDerivAt_dinv` l.5199,
  `s27v_b_dext_det` l.5210, `s27v_b_dext_coe` l.5215, `s27v_b_dext_infty` l.5225, `s27v_b_factor`
  l.5230, `s27v_fSym_disc` l.5259.
-/

open Complex Set Metric Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal NNReal Real ComplexConjugate

noncomputable section

namespace Thurston.MS.LZ

/-! ## From `Ch05/S21_UniversalTeichmuller.lean` -/

open scoped Classical in
/-- The normalized solution `f_μ` (Theorem 13.7): the quasiconformal map of the plane with complex
characteristic `μ` fixing `0, 1, ∞`. -/
def normalizedSolution (μ : ℂ → ℂ) : ℂ → ℂ :=
  if h : ∃ f : ℂ → ℂ, IsNormalizedSolution f μ then h.choose else id

/-- The lower half-plane is open.  (Companion to `isOpen_upperHalf` in §5; kept here rather than
beside it only to stay out of a concurrently edited file, and could be hoisted later.) -/
theorem isOpen_lowerHalf : IsOpen lowerHalf := isOpen_lt continuous_im continuous_const

/-! ## From `Ch04/S17_BoundaryValues.lean` -/

/-- `g` is a `K`-q.c. self-map of the upper half-plane with boundary values `h` on `ℝ`. -/
def HasQCExtensionH (h : ℝ → ℝ) (g : ℂ → ℂ) (K : ℝ) : Prop :=
  IsKQC g upperHalf K ∧ g '' upperHalf = upperHalf ∧
    ∃ G : ExtPlane → ExtPlane, IsHomeoExtension g upperHalf upperHalf G ∧ G extInf = extInf ∧
      ∀ x : ℝ, G ((x : ℂ) : ExtPlane) = (((h x : ℝ) : ℂ) : ExtPlane)


/-- A boundary extension `G` of a self-map `g` of `ℍ` with `G ∞ = ∞` forces `g(z) → ∞` as `z → ∞` in `ℍ`: `G` is
continuous at `∞` within `closure ℍ` in `ℂ̄`, and `z → ∞` in `ℂ` means `↑z → ∞` in `ℂ̄`. -/
theorem b4_ext_tendsto_cocompact {g : ℂ → ℂ} {G : ExtPlane → ExtPlane}
    (hG : IsHomeoExtension g upperHalf upperHalf G) (hGinf : G extInf = extInf) :
    Tendsto g (cocompact ℂ ⊓ 𝓟 upperHalf) (cocompact ℂ) := by
  have hcoe : Tendsto ((↑) : ℂ → ExtPlane) (cocompact ℂ ⊓ 𝓟 upperHalf)
      (𝓝[closure (toExt upperHalf)] extInf) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_inf_of_right (mem_principal.2 fun z hz =>
      subset_closure (show ((z : ℂ) : ExtPlane) ∈ toExt upperHalf from mem_image_of_mem _ hz))⟩
    rw [← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty.mono_left inf_le_left
  have hGt : Tendsto (G ∘ ((↑) : ℂ → ExtPlane)) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 extInf) := by
    have h := (hG.2.1 extInf s13x_rf_infty_mem_closure).tendsto.comp hcoe
    rwa [hGinf] at h
  have heq : (G ∘ ((↑) : ℂ → ExtPlane)) =ᶠ[cocompact ℂ ⊓ 𝓟 upperHalf]
      (fun z => ((g z : ℂ) : ExtPlane)) :=
    mem_inf_of_right (mem_principal.2 fun z hz => hG.1 z hz)
  have hlim : Tendsto g (cocompact ℂ ⊓ 𝓟 upperHalf) (comap ((↑) : ℂ → ExtPlane) (𝓝 extInf)) :=
    tendsto_comap_iff.2 (hGt.congr' heq)
  rwa [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at hlim

/-- A continuous map `G₀` of the plane equal to `g` on `ℍ` agrees on `ℝ` with the boundary extension `G` of `g`:
approach `x ∈ ℝ` from inside `ℍ` and use the continuity of `G` within `closure ℍ` in `ℂ̄`. -/
theorem b4_ext_coe_eq_of_real {g G₀ : ℂ → ℂ} {G : ExtPlane → ExtPlane}
    (hG : IsHomeoExtension g upperHalf upperHalf G) (hG₀ : Continuous G₀)
    (hG₀g : EqOn G₀ g upperHalf) (x : ℝ) :
    ((G₀ (x : ℂ) : ℂ) : ExtPlane) = G ((x : ℂ) : ExtPlane) := by
  have hx : (x : ℂ) ∈ closure upperHalf := by
    rw [show upperHalf = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    exact (Complex.ofReal_im x).ge
  have : (𝓝[upperHalf] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h₁ : Tendsto (fun z => ((G₀ z : ℂ) : ExtPlane)) (𝓝[upperHalf] (x : ℂ))
      (𝓝 ((G₀ (x : ℂ) : ℂ) : ExtPlane)) :=
    ((OnePoint.continuous_coe.comp hG₀).tendsto _).mono_left nhdsWithin_le_nhds
  have hcoe : Tendsto ((↑) : ℂ → ExtPlane) (𝓝[upperHalf] (x : ℂ))
      (𝓝[closure (toExt upperHalf)] ((x : ℂ) : ExtPlane)) :=
    OnePoint.continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun z hz =>
      subset_closure (show ((z : ℂ) : ExtPlane) ∈ toExt upperHalf from mem_image_of_mem _ hz)
  have h₂ : Tendsto (G ∘ ((↑) : ℂ → ExtPlane)) (𝓝[upperHalf] (x : ℂ))
      (𝓝 (G ((x : ℂ) : ExtPlane))) :=
    (hG.2.1 _ (s13x_rf_coe_mem_closure (Complex.ofReal_im x).ge)).tendsto.comp hcoe
  have heq : (fun z => ((G₀ z : ℂ) : ExtPlane)) =ᶠ[𝓝[upperHalf] (x : ℂ)]
      (G ∘ ((↑) : ℂ → ExtPlane)) :=
    eventually_nhdsWithin_of_forall fun z hz => by
      show ((G₀ z : ℂ) : ExtPlane) = G z
      rw [hG₀g hz, hG.1 z hz]
  exact tendsto_nhds_unique (h₁.congr' heq) h₂

/-- The reflected extension: a `K`-q.c. self-map `g` of `ℍ` with boundary values `h` fixing `∞` extends to a `K`-q.c.
map of the plane onto itself that equals `h` on `ℝ` (`qc_reflection_extension`, whose hypothesis at `∞` follows from
`G ∞ = ∞` and the continuity of `G`; on `ℝ` the extension agrees with `G` by continuity). -/
theorem b4_qs_extension {h : ℝ → ℝ} {g : ℂ → ℂ} {K : ℝ} (hg : HasQCExtensionH h g K) :
    ∃ G₀ : ℂ → ℂ, IsKQC G₀ univ K ∧ G₀ '' univ = univ ∧ ∀ x : ℝ, G₀ (x : ℂ) = (h x : ℂ) := by
  obtain ⟨hgK, himg, G, hG, hGinf, hGh⟩ := hg
  obtain ⟨G₀, hG₀K, hG₀s, hG₀g, -⟩ :=
    qc_reflection_extension hgK himg (b4_ext_tendsto_cocompact hG hGinf)
  exact ⟨G₀, hG₀K, hG₀s, fun x => OnePoint.coe_injective
    ((b4_ext_coe_eq_of_real hG (continuousOn_univ.1 hG₀K.2.2.1.1) hG₀g x).trans (hGh x))⟩

/-- A strictly decreasing `4`-tuple of reals is not in cyclically strictly increasing order: every cyclic shift
`i ↦ y (i + k)` has two consecutive indices (`0, 1` for `k ≠ 3`, `1, 2` for `k = 3`) that do not wrap around. -/
theorem b4_mono_not_cyclicStrictMono_of_strictAnti {y : Fin 4 → ℝ} (hy : StrictAnti y) :
    ¬ CyclicStrictMono y := by
  rintro ⟨k, hk⟩
  have h01 := hk (show (0 : Fin 4) < 1 by decide)
  have h12 := hk (show (1 : Fin 4) < 2 by decide)
  have a01 := hy (show (0 : Fin 4) < 1 by decide)
  have a12 := hy (show (1 : Fin 4) < 2 by decide)
  have a23 := hy (show (2 : Fin 4) < 3 by decide)
  fin_cases k <;> simp at h01 h12 <;> linarith

/-- The boundary values `h` of a `K`-q.c. self-map of `ℍ` fixing `∞` form an increasing homeomorphism of `ℝ` onto `ℝ`:
`h` is continuous and injective, increasing by sense preservation (the cyclic order of boundary points is preserved,
`cyclicOrder_preserved_of_isHomeoExtension_of_fixes_infty` with the local winding `qcl_r_hloc_of_isKQC`), and
`h(x) → ±∞` as `x → ±∞` since `G ∞ = ∞`. -/
theorem b4_qs_monotone {h : ℝ → ℝ} {g : ℂ → ℂ} {K : ℝ} (hg : HasQCExtensionH h g K) :
    StrictMono h ∧ Continuous h ∧ Tendsto h atTop atTop ∧ Tendsto h atBot atBot := by
  obtain ⟨G₀, hG₀, hG₀s, hG₀h⟩ := b4_qs_extension hg
  obtain ⟨hgK, hgs, G, hG, hinf, hGh⟩ := hg
  obtain ⟨e, he⟩ := t1_homeomorph hG₀ hG₀s
  have heh : ∀ x : ℝ, e (x : ℂ) = (h x : ℂ) := fun x => by rw [he, hG₀h x]
  -- continuity and injectivity: `h x = Re e(x)`
  have hcont : Continuous h := by
    have hfun : h = fun x : ℝ => (e (x : ℂ)).re := funext fun x => by rw [heh x, Complex.ofReal_re]
    rw [hfun]
    exact Complex.continuous_re.comp (e.continuous.comp Complex.continuous_ofReal)
  have hinj : Function.Injective h := fun a b hab =>
    Complex.ofReal_injective (e.injective (by rw [heh a, heh b, hab]))
  -- orientation: a decreasing `h` would reverse the cyclic order of `0, 1, 2, 3`
  have hmono : StrictMono h := by
    refine (hcont.strictMono_of_inj hinj).resolve_right fun hanti => ?_
    have hI : I ∈ upperHalf := by
      show (0 : ℝ) < I.im
      simp
    have hx : StrictMono fun i : Fin 4 => ((i : ℕ) : ℝ) := fun i j hij =>
      Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    have hcyc := cyclicOrder_preserved_of_isHomeoExtension_of_fixes_infty hG hgs hinf hI
      (qcl_r_hloc_of_isKQC hgK hI) (fun i : Fin 4 => ((i : ℕ) : ℝ))
      ⟨0, by simpa only [add_zero] using hx⟩ (fun i => h ((i : ℕ) : ℝ)) (fun i => hGh _)
    exact b4_mono_not_cyclicStrictMono_of_strictAnti (hanti.comp_strictMono hx) hcyc
  -- `|h x| = ‖e(x)‖ → ∞` as `x → ±∞`
  have habs : Tendsto (fun x : ℝ => |h x|) (atTop ⊔ atBot) atTop := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (atTop ⊔ atBot) (cocompact ℂ) :=
      Complex.isUniformEmbedding_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left
        (sup_le atTop_le_cocompact atBot_le_cocompact)
    refine (tendsto_norm_cocompact_atTop.comp (e.isClosedEmbedding.tendsto_cocompact.comp h1)).congr
      fun x => ?_
    simp only [Function.comp_apply, heh, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hmono, hcont, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-(2 * |h 0|)) (habs.mono_left le_sup_left))
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h0 := hmono.monotone hx
    rcases le_or_gt 0 (h x) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith [abs_nonneg (h 0)]
    · rw [abs_of_neg hneg]
      linarith [neg_abs_le (h 0)]
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (2 * |h 0|)
      (tendsto_neg_atTop_atBot.comp (habs.mono_left le_sup_right)))
    filter_upwards [eventually_le_atBot 0] with x hx
    have h0 := hmono.monotone hx
    simp only [Function.comp_apply]
    rcases le_or_gt (h x) 0 with hnp | hpos
    · rw [abs_of_nonpos hnp]
      linarith [abs_nonneg (h 0)]
    · rw [abs_of_pos hpos]
      linarith [le_abs_self (h 0)]

/-- An affine map `z ↦ α z + β` with `α ≠ 0` is a conformal map of the plane onto itself. -/
theorem b4_rat_affine_conformal {α : ℂ} (β : ℂ) (hα : α ≠ 0) :
    IsConformalOnto (fun z => α * z + β) univ univ := by
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · intro z _ w _ hzw
    simpa [hα] using hzw
  · refine eq_univ_of_forall fun w => ⟨(w - β) / α, mem_univ _, ?_⟩
    field_simp
    ring

/-- Pre- and post-composing a `K`-q.c. map `G₀` of the plane onto itself with the affine maps `z ↦ α z + β` and
`w ↦ γ w + δ` (`α, γ ≠ 0`) gives a `K`-q.c. map of the plane onto itself. -/
theorem b4_rat_affine_comp {G₀ : ℂ → ℂ} {K : ℝ} (hG : IsKQC G₀ univ K) (hs : G₀ '' univ = univ)
    {α γ : ℂ} (β δ : ℂ) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    IsKQC (fun z => γ * G₀ (α * z + β) + δ) univ K ∧ (fun z => γ * G₀ (α * z + β) + δ) '' univ = univ := by
  have h₁ := b4_rat_affine_conformal β hα
  have h₂ := b4_rat_affine_conformal δ hγ
  have hc := thm7_1_comp (thm7_1_comp (isKQC_one_of_conformal isOpen_univ h₁) hG (subset_univ _))
    (isKQC_one_of_conformal isOpen_univ h₂) (subset_univ _)
  rw [one_mul, mul_one] at hc
  refine ⟨hc, ?_⟩
  change ((fun w => γ * w + δ) ∘ (G₀ ∘ fun z => α * z + β)) '' univ = univ
  rw [image_comp, image_comp, h₁.2.2, hs, h₂.2.2]

/-! ## From `Ch06/S22_RiemannSurfaces.lean` -/

/-- The inverse Cayley transform `w ↦ i(1 + w)/(1 - w)` maps the unit disc conformally onto the upper half-plane. -/
theorem s35a_x_isConformalOnto_cayleyInv : IsConformalOnto cayleyInv unitDisc upperHalf := by
  refine ⟨?_, fun w₁ h₁ w₂ h₂ heq => ?_, ?_⟩
  · intro w hw
    have hden := cayleyInv_den_ne_zero (mem_ball_zero_iff.mp hw)
    refine DifferentiableAt.differentiableWithinAt ?_
    have hfun : cayleyInv = fun v : ℂ => I * (1 + v) / (1 - v) := rfl
    rw [hfun]
    exact (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => I * (1 + v)) w).div
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => 1 - v) w) hden
  · calc w₁ = cayley (cayleyInv w₁) := (cayley_cayleyInv (mem_ball_zero_iff.mp h₁)).symm
      _ = cayley (cayleyInv w₂) := by rw [heq]
      _ = w₂ := cayley_cayleyInv (mem_ball_zero_iff.mp h₂)
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact cayleyInv_mem_upperHalf (mem_ball_zero_iff.mp hw)
    · intro hz
      exact ⟨cayley z, cayley_mem_unitDisc hz, cayleyInv_cayley hz⟩

/-! ## From `Ch06/S23_QCOnSurfaces.lean` -/

/-- A holomorphic map with a holomorphic left inverse near a point has nonzero derivative there. -/
theorem s23_deriv_ne_zero {h k : ℂ → ℂ} {a : ℂ} (hh : DifferentiableAt ℂ h a)
    (hk : DifferentiableAt ℂ k (h a)) (hkh : ∀ᶠ w in 𝓝 a, k (h w) = w) : deriv h a ≠ 0 := by
  have hev : (k ∘ h) =ᶠ[𝓝 a] id := hkh
  have h1 : deriv (k ∘ h) a = 1 := by rw [hev.deriv_eq, deriv_id]
  rw [deriv_comp a hk hh] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- **Wirtinger chain rule, holomorphic post-composition, at every point**: if `h` is holomorphic at `g z` with a
holomorphic left inverse `k` near `g z` and `g` is continuous at `z`, then `∂(h ∘ g) = h'(g z) ∂g` and
`∂̄(h ∘ g) = h'(g z) ∂̄g` at `z` (`eq6_5`; if `g` is not differentiable at `z`, neither is `h ∘ g = k⁻¹ ∘ …`, and both
sides vanish). -/
theorem s23_wirtinger_comp_left {g h k : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z)
    (hh : DifferentiableAt ℂ h (g z)) (hk : DifferentiableAt ℂ k (h (g z)))
    (hkh : ∀ᶠ w in 𝓝 (g z), k (h w) = w) :
    dz (h ∘ g) z = deriv h (g z) * dz g z ∧ dzbar (h ∘ g) z = deriv h (g z) * dzbar g z := by
  by_cases hd : DifferentiableAt ℝ g z
  · exact eq6_5 hd hh
  · have hd' : ¬ DifferentiableAt ℝ (h ∘ g) z := by
      intro hhg
      apply hd
      have hev : g =ᶠ[𝓝 z] k ∘ (h ∘ g) := by
        filter_upwards [hg.tendsto.eventually hkh] with w hw
        exact hw.symm
      exact ((hk.restrictScalars ℝ).comp z hhg).congr_of_eventuallyEq hev
    simp [dz, dzbar, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

/-- **Wirtinger chain rule, holomorphic pre-composition, at every point**: if `T` is holomorphic at `z` with a
holomorphic local inverse `S`, then `∂(g ∘ T) = ∂g(T z) T'(z)` and `∂̄(g ∘ T) = ∂̄g(T z) conj T'(z)` at `z` (`eq6_4`;
if `g` is not differentiable at `T z`, neither is `g ∘ T`, and both sides vanish). -/
theorem s23_wirtinger_comp_right {g T S : ℂ → ℂ} {z : ℂ} (hT : DifferentiableAt ℂ T z)
    (hS : DifferentiableAt ℂ S (T z)) (hST : ∀ᶠ w in 𝓝 z, S (T w) = w)
    (hTS : ∀ᶠ u in 𝓝 (T z), T (S u) = u) :
    dz (g ∘ T) z = dz g (T z) * deriv T z ∧ dzbar (g ∘ T) z = dzbar g (T z) * conj (deriv T z) := by
  by_cases hd : DifferentiableAt ℝ g (T z)
  · exact eq6_4 hT hd
  · have hd' : ¬ DifferentiableAt ℝ (g ∘ T) z := by
      intro hgT
      apply hd
      have hSTz : S (T z) = z := hST.self_of_nhds
      have h1 : DifferentiableAt ℝ ((g ∘ T) ∘ S) (T z) := by
        refine DifferentiableAt.comp (T z) ?_ (hS.restrictScalars ℝ)
        rw [hSTz]
        exact hgT
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hTS] with u hu
      simp only [Function.comp_apply, hu]
    simp [dz, dzbar, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

/-- The complex dilatation is unchanged by a holomorphic post-composition (`s23_wirtinger_comp_left`). -/
theorem s23_dilatation_comp_left {g h k : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z)
    (hh : DifferentiableAt ℂ h (g z)) (hk : DifferentiableAt ℂ k (h (g z)))
    (hkh : ∀ᶠ w in 𝓝 (g z), k (h w) = w) : complexDilatation (h ∘ g) z = complexDilatation g z := by
  obtain ⟨h1, h2⟩ := s23_wirtinger_comp_left hg hh hk hkh
  rw [complexDilatation, complexDilatation, h1, h2, mul_div_mul_left _ _ (s23_deriv_ne_zero hh hk hkh)]

/-- The complex dilatation under a holomorphic pre-composition: `μ_{g ∘ T}(z) = μ_g(T z) conj T'(z)/T'(z)`
(`s23_wirtinger_comp_right`). -/
theorem s23_dilatation_comp_right {g T S : ℂ → ℂ} {z : ℂ} (hT : DifferentiableAt ℂ T z)
    (hS : DifferentiableAt ℂ S (T z)) (hST : ∀ᶠ w in 𝓝 z, S (T w) = w)
    (hTS : ∀ᶠ u in 𝓝 (T z), T (S u) = u) :
    complexDilatation (g ∘ T) z = complexDilatation g (T z) * (conj (deriv T z) / deriv T z) := by
  obtain ⟨h1, h2⟩ := s23_wirtinger_comp_right (g := g) hT hS hST hTS
  have hT' : deriv T z ≠ 0 := s23_deriv_ne_zero hT hS hST
  rw [complexDilatation, complexDilatation, h1, h2]
  field_simp

/-- **C2 helper** (pulling an a.e. statement back through a q.c. map): if `φ` is `K`-q.c. on `U` with `φ(U) ⊆ D` and
`P` holds a.e. on `D`, then `P ∘ φ` holds a.e. on `U` (`abT_ae_image` for the inverse map, `thm7_2_inv`). -/
theorem s23_c2_ae_pullback {φ : ℂ → ℂ} {U D : Set ℂ} {K : ℝ} (hφ : IsKQC φ U K) (hsub : φ '' U ⊆ D)
    {P : ℂ → Prop} (h : ∀ᵐ u ∂(volume.restrict D), P u) : ∀ᵐ w ∂(volume.restrict U), P (φ w) := by
  have hleft : LeftInvOn (Function.invFunOn φ U) φ U := hφ.2.2.1.2.1.leftInvOn_invFunOn
  have h2 := abT_ae_image (thm7_2_inv hφ) (p := fun w => P (φ w)) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h,
      ae_restrict_mem (isOpen_image_of_isKQC hφ).measurableSet] with u hu huD
    show P (φ (Function.invFunOn φ U u))
    rw [Function.invFunOn_eq huD]
    exact hu)
  rwa [hleft.image_image] at h2

/-! ## From `Ch06/S24_QuasiFuchsian.lean` -/

/-- A property which holds a.e. on `ℍ` and a.e. on `𝕃` holds a.e. on `ℂ` (the real axis is null). -/
theorem k24_ae_of_halves {p : ℂ → Prop} (hU : ∀ᵐ z ∂(volume.restrict upperHalf), p z)
    (hL : ∀ᵐ z ∂(volume.restrict lowerHalf), p z) : ∀ᵐ z, p z := by
  have hnull : ∀ᵐ z : ℂ, z ∉ {w : ℂ | w.im = 0} :=
    measure_eq_zero_iff_ae_notMem.1 gzE_volume_im_eq_zero
  rw [ae_restrict_iff' isOpen_upperHalf.measurableSet] at hU
  rw [ae_restrict_iff' isOpen_lowerHalf.measurableSet] at hL
  filter_upwards [hU, hL, hnull] with z h1 h2 h3
  rcases lt_or_gt_of_ne (h3 : z.im ≠ 0) with h | h
  · exact h2 h
  · exact h1 h

/-! ## From `Ch07/S27_TeichmullerExistence.lean` -/

/-- Verbatim copy of S33 `symmetricExtension` (S33 imports S27, so it cannot be imported here);
`s27u_symExt = symmetricExtension` holds by `rfl`.  (33.3): the symmetric extension `μ(z) = conj μ(z̄)` of `μ` to the
lower half-plane. -/
def s27u_symExt (μ : ℂ → ℂ) (z : ℂ) : ℂ := if z.im < 0 then conj (μ (conj z)) else μ z

/-- Verbatim copy of S33 `fMuSym` (S33 imports S27, so it cannot be imported here); `s27u_fSym = fMuSym` holds by
`rfl`.  `f^μ`: the normalized solution, fixing `0, 1, ∞`, of the Beltrami equation with the symmetrically extended
coefficient `s27u_symExt μ`. -/
def s27u_fSym (μ : ℂ → ℂ) : ℂ → ℂ := normalizedSolution (s27u_symExt μ)

/-- Verbatim copy of S33 `bg_s_conj_preimage_upperHalf` (S33 imports S27, so it cannot be imported here).
Complex conjugation maps `𝕃` onto `ℍ`: the preimage of `ℍ` under `z ↦ z̄` is `𝕃`. -/
theorem s27u_b_s_conj_preimage_upperHalf : (fun z : ℂ => conj z) ⁻¹' upperHalf = lowerHalf := by
  ext z
  simp only [mem_preimage, upperHalf, lowerHalf, mem_ofPred_eq, Complex.conj_im, neg_pos]

/-- Verbatim copy of S33 `bg_s_beltrami` (S33 imports S27, so it cannot be imported here).
The symmetric extension of a Beltrami coefficient on `ℍ` bounded by `k` is a Beltrami coefficient on `ℂ` bounded
by `k`: on `𝕃` it is `conj ∘ μ ∘ conj`, conjugation maps `𝕃` measure-preservingly onto `ℍ`, and `ℝ` is null. -/
theorem s27u_b_s_beltrami {μ : ℂ → ℂ} {k : ℝ} (hμ : IsBeltramiCoeff μ upperHalf k) :
    IsBeltramiCoeff (s27u_symExt μ) univ k := by
  have hmp : MeasurePreserving (fun z : ℂ => conj z) (volume.restrict lowerHalf)
      (volume.restrict upperHalf) := by
    have h := gzE_conj_measurePreserving.restrict_preimage isOpen_upperHalf.measurableSet
    rwa [s27u_b_s_conj_preimage_upperHalf] at h
  rw [IsBeltramiCoeff, Measure.restrict_univ]
  refine ⟨?_, ?_⟩
  · -- measurability: `conj ∘ μ ∘ conj` on `𝕃`, and `μ` on `{Im z ≥ 0} = ℍ ∪ ℝ` with `ℝ` null
    have hL : AEStronglyMeasurable (fun z => conj (μ (conj z))) (volume.restrict lowerHalf) :=
      Complex.continuous_conj.comp_aestronglyMeasurable (hμ.1.comp_measurePreserving hmp)
    have hC : AEStronglyMeasurable μ (volume.restrict lowerHalfᶜ) := by
      have hsplit : lowerHalfᶜ = upperHalf ∪ {z : ℂ | z.im = 0} := by
        ext z
        simp only [mem_compl_iff, lowerHalf, upperHalf, mem_union, mem_ofPred_eq, not_lt]
        constructor
        · intro h
          rcases h.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr h.symm
        · rintro (h | h)
          · exact h.le
          · exact h.ge
      rw [hsplit, aestronglyMeasurable_union_iff]
      refine ⟨hμ.1, ?_⟩
      rw [Measure.restrict_eq_zero.2 gzE_volume_im_eq_zero]
      exact aestronglyMeasurable_zero_measure μ
    classical
    have heq : s27u_symExt μ = lowerHalf.piecewise (fun z => conj (μ (conj z))) μ := by
      funext z
      by_cases hz : z.im < 0
      · rw [Set.piecewise_eq_of_mem lowerHalf _ _ (show z ∈ lowerHalf from hz), s27u_symExt,
          ite_eq_left hz]
      · rw [Set.piecewise_eq_of_notMem lowerHalf _ _ (show z ∉ lowerHalf from hz), s27u_symExt,
          ite_eq_right hz]
    rw [heq]
    exact hL.piecewise isOpen_lowerHalf.measurableSet.nullMeasurableSet hC
  · -- the bound: `σ = μ` on `ℍ`, and `‖σ z‖ = ‖μ z̄‖` on `𝕃`
    refine k24_ae_of_halves ?_ ?_
    · filter_upwards [hμ.2, ae_restrict_mem isOpen_upperHalf.measurableSet] with z h1 h2
      rw [s27u_symExt, ite_eq_right (not_lt.2 (le_of_lt h2))]
      exact h1
    · filter_upwards [hmp.quasiMeasurePreserving.ae hμ.2,
        ae_restrict_mem isOpen_lowerHalf.measurableSet] with z h1 h2
      rw [s27u_symExt, ite_eq_left (show z.im < 0 from h2), Complex.norm_conj]
      exact h1

/-- **[U4, stub; COPY] The symmetric solution.**  This is S33 `bg_sym_spec` (l.374), verbatim up to the `s27u_` names.
For `‖μ‖ ≤ k < 1` a.e. on `ℍ`: the symmetric extension is a Beltrami coefficient on `ℂ` bounded by `k`; `f^μ` is its
normalized solution, `(1 + k)/(1 - k)`-q.c. on `ℂ`; and it is the only one.

*Why true.*  Proved in S33, axiom-clean; this exact statement is `s27u_probe_U4` in `s27t/stageU/U_truth_probe.lean`
(`:= bg_sym_spec hk₀ hk hμ`).  Apply Theorem 13.7 (`thm13_7_normalized_existence`, S13 l.5763) to the symmetric
coefficient.  Its measurability and bound hold because `z ↦ z̄` maps `𝕃` onto `ℍ` measure-preservingly and `ℝ` is
null.

*Copy.*  From S33: `bg_s_conj_preimage_upperHalf` l.173, `bg_s_beltrami` l.179, `bg_sym_spec` l.374.  S33 l.94–98
(`symmetricExtension`, `fMuSym`) are already `s27u_symExt`, `s27u_fSym` here.  Use S24 `k24_ae_of_halves` (l.54,
upstream) for `bg_ae_of_halves`.  Everything they use is upstream (S05 `gzE_conj_measurePreserving`,
`gzE_volume_im_eq_zero`).

*Estimate.*  ≈ 75 lines (copy). -/
theorem s27u_sym_spec {μ : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1) (hμ : IsBeltramiCoeff μ upperHalf k) :
    IsBeltramiCoeff (s27u_symExt μ) univ k ∧ IsNormalizedSolution (s27u_fSym μ) (s27u_symExt μ) ∧
      IsKQC (s27u_fSym μ) univ ((1 + k) / (1 - k)) ∧
      ∀ g : ℂ → ℂ, IsNormalizedSolution g (s27u_symExt μ) → g = s27u_fSym μ := by
  have hσ := s27u_b_s_beltrami hμ
  obtain ⟨f₀, hf₀, hK, huniq⟩ := thm13_7_normalized_existence hk₀ hk hσ
  have hex : ∃ f : ℂ → ℂ, IsNormalizedSolution f (s27u_symExt μ) := ⟨f₀, hf₀⟩
  have hspec : IsNormalizedSolution (s27u_fSym μ) (s27u_symExt μ) := by
    rw [s27u_fSym, normalizedSolution, dite_eq_left hex]
    exact hex.choose_spec
  have heq : s27u_fSym μ = f₀ := huniq _ hspec
  refine ⟨hσ, hspec, ?_, fun g hg => (huniq g hg).trans heq.symm⟩
  rw [heq]
  exact hK

/-- Verbatim copy of S33 `bg_dilatation_conj` (S33 imports S27, so it cannot be imported here).
The complex dilatation of the reflected map `z ↦ conj (f (conj z))` at `z` is the conjugate of that of `f` at
`conj z` (`abR_x_dz_dzbar_conj`; where `f` is not differentiable both sides vanish). -/
theorem s27u_b_dilatation_conj (f : ℂ → ℂ) (z : ℂ) :
    complexDilatation (fun w => conj (f (conj w))) z = conj (complexDilatation f (conj z)) := by
  by_cases hd : DifferentiableAt ℝ f (conj z)
  · obtain ⟨-, h1, h2⟩ := abR_x_dz_dzbar_conj hd
    rw [complexDilatation, complexDilatation, h1, h2, map_div₀]
  · have hd' : ¬ DifferentiableAt ℝ (fun w => conj (f (conj w))) z := by
      intro h
      apply hd
      have h' : DifferentiableAt ℝ (fun w => conj (f (conj w))) (conj (conj z)) := by
        rwa [Complex.conj_conj]
      simpa only [Complex.conj_conj] using (abR_x_dz_dzbar_conj h').1
    simp [complexDilatation, dz, dzbar, fderiv_zero_of_not_differentiableAt hd,
      fderiv_zero_of_not_differentiableAt hd']

/-- Verbatim copy of S33 `bg_s_symm_conj` (S33 imports S27, so it cannot be imported here).
The symmetric extension is symmetric off `ℝ`: `conj σ(z̄) = σ(z)` for `Im z ≠ 0`. -/
theorem s27u_b_s_symm_conj (μ : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    conj (s27u_symExt μ (conj z)) = s27u_symExt μ z := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hc : ¬ (conj z).im < 0 := by
      rw [Complex.conj_im]
      linarith
    rw [s27u_symExt, ite_eq_right hc, s27u_symExt, ite_eq_left h]
  · have hc : (conj z).im < 0 := by
      rw [Complex.conj_im]
      linarith
    rw [s27u_symExt, ite_eq_left hc, Complex.conj_conj, Complex.conj_conj, s27u_symExt,
      ite_eq_right (not_lt.2 h.le)]

/-- Verbatim copy of S33 `bg_s_conj_comm` (S33 imports S27, so it cannot be imported here).
The unique normalized solution `f` for a symmetric extension commutes with the reflection `z ↦ z̄`:
`z ↦ conj f(z̄)` is again a normalized solution for it (`abR_x_isKQC_conj`, `bg_dilatation_conj`, and `bg_s_symm_conj`
off the null line `ℝ`), so it is `f` by uniqueness. -/
theorem s27u_b_s_conj_comm {μ f : ℂ → ℂ} (hN : IsNormalizedSolution f (s27u_symExt μ))
    (huniq : ∀ g : ℂ → ℂ, IsNormalizedSolution g (s27u_symExt μ) → g = f) (z : ℂ) :
    f (conj z) = conj (f z) := by
  obtain ⟨⟨K, hK⟩, hs, h0, h1, hd⟩ := hN
  have hgK : IsKQC (fun w => conj (f (conj w))) univ K := by
    have h := abR_x_isKQC_conj hK
    rwa [preimage_univ] at h
  have hgs : (fun w => conj (f (conj w))) '' univ = univ := by
    refine eq_univ_of_forall fun w => ?_
    have hw : conj w ∈ f '' univ := by
      rw [hs]
      exact mem_univ _
    obtain ⟨v, -, hv⟩ := hw
    exact ⟨conj v, mem_univ _, by simp only [Complex.conj_conj, hv]⟩
  have hnull : ∀ᵐ w : ℂ, w ∉ {v : ℂ | v.im = 0} :=
    measure_eq_zero_iff_ae_notMem.1 gzE_volume_im_eq_zero
  have hgd : ∀ᵐ w, complexDilatation (fun w => conj (f (conj w))) w = s27u_symExt μ w := by
    filter_upwards [gzE_conj_measurePreserving.quasiMeasurePreserving.ae hd, hnull] with w hw1 hw2
    rw [s27u_b_dilatation_conj, hw1]
    exact s27u_b_s_symm_conj μ hw2
  have hg : IsNormalizedSolution (fun w => conj (f (conj w))) (s27u_symExt μ) :=
    ⟨⟨_, hgK⟩, hgs, by simp [h0], by simp [h1], hgd⟩
  have h := congrFun (huniq _ hg) z
  rw [← h, Complex.conj_conj]

/-- Verbatim copy of S33 `bg_s_not_swap` (S33 imports S27, so it cannot be imported here).
A `K`-q.c. self-map `Ψ` of `ℂ` which is real on `ℝ` and fixes `0` and `1` cannot map `ℍ` onto `𝕃`: otherwise `-Ψ`
would be a `K`-q.c. self-map of `ℍ` fixing `∞` with boundary values `x ↦ -Re Ψ(x)`, which are increasing by
`b4_qs_monotone` but take the values `0` at `0` and `-1` at `1` (the argument of `ut_w0_not_swap`). -/
theorem s27u_b_s_not_swap {Ψ : ℂ → ℂ} {K : ℝ} (hΨ : IsKQC Ψ univ K) (hs : Ψ '' univ = univ)
    (hreal : ∀ x : ℝ, (Ψ x).im = 0) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1) : Ψ '' upperHalf ≠ lowerHalf := by
  intro hswap
  obtain ⟨e, he⟩ := t1_homeomorph hΨ hs
  set E : ExtPlane ≃ₜ ExtPlane := (e.trans (Homeomorph.neg ℂ)).onePointCongr with hEdef
  have hEc : ∀ z : ℂ, E (z : ExtPlane) = ((-Ψ z : ℂ) : ExtPlane) := fun z => by
    rw [hEdef, Homeomorph.onePointCongr_apply, OnePoint.map_some, Homeomorph.trans_apply,
      Homeomorph.coe_neg, he]
  obtain ⟨hK, -⟩ := b4_rat_affine_comp hΨ hs (0 : ℂ) (0 : ℂ) one_ne_zero (neg_ne_zero.2 one_ne_zero)
  have hfun : (fun z => (-1 : ℂ) * Ψ (1 * z + 0) + 0) = fun z => -Ψ z := by
    funext z
    simp
  rw [hfun] at hK
  have hgK : IsKQC (fun z => -Ψ z) upperHalf K :=
    ac_t_isKQC_restrict hK isOpen_upperHalf (subset_univ _)
  have hgs : (fun z => -Ψ z) '' upperHalf = upperHalf := by
    rw [← Set.image_image (fun w : ℂ => -w) Ψ, hswap]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show 0 < (-z).im
      rw [Complex.neg_im]
      exact neg_pos.2 hz
    · intro hw
      refine ⟨-w, ?_, neg_neg w⟩
      show (-w).im < 0
      rw [Complex.neg_im]
      exact neg_neg_iff_pos.2 hw
  have htoExt : E '' toExt upperHalf = toExt upperHalf := by
    unfold toExt
    rw [Set.image_image]
    simp_rw [hEc]
    rw [← Set.image_image (fun w : ℂ => (w : ExtPlane)) (fun z => -Ψ z), hgs]
  have hext : IsHomeoExtension (fun z => -Ψ z) upperHalf upperHalf E := by
    refine ⟨fun z _ => hEc z, E.continuous.continuousOn, E.injective.injOn, ?_⟩
    rw [Homeomorph.image_closure, htoExt]
  have hmono := (b4_qs_monotone (h := fun x : ℝ => -(Ψ x).re)
    ⟨hgK, hgs, E, hext, rfl, fun x => by
      rw [hEc]
      congr 1
      exact Complex.ext (by simp) (by simp [hreal x])⟩).1
  have h01 := hmono (show (0 : ℝ) < 1 from one_pos)
  norm_num [h0, h1] at h01

/-- Verbatim copy of S33 `bg_s_image_upperHalf` (S33 imports S27, so it cannot be imported here).
A `K`-q.c. self-map `Ψ` of `ℂ` fixing `0` and `1` and commuting with `z ↦ z̄` maps `ℍ` onto `ℍ`: `Ψ(z)` is real
only for real `z` (symmetry and injectivity), so the connected set `Ψ(ℍ)` lies in `ℍ` or in `𝕃`; by symmetry and
surjectivity it is then all of `ℍ` or all of `𝕃`, and the latter is excluded by `bg_s_not_swap`. -/
theorem s27u_b_s_image_upperHalf {Ψ : ℂ → ℂ} {K : ℝ} (hΨ : IsKQC Ψ univ K) (hs : Ψ '' univ = univ)
    (h0 : Ψ 0 = 0) (h1 : Ψ 1 = 1) (hsym : ∀ z, Ψ (conj z) = conj (Ψ z)) : Ψ '' upperHalf = upperHalf := by
  obtain ⟨e, he⟩ := t1_homeomorph hΨ hs
  have hc : Continuous Ψ := he ▸ e.continuous
  have hinj : Function.Injective Ψ := he ▸ e.injective
  have hsurj : Function.Surjective Ψ := he ▸ e.surjective
  -- `Ψ` is real exactly on `ℝ`
  have hreal : ∀ x : ℝ, (Ψ x).im = 0 := fun x => by
    have h := hsym x
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have hre : ∀ z : ℂ, z.im = 0 → (Ψ z).im = 0 := fun z hz => by
    have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [hz, Complex.ofReal_im])
    rw [hz']
    exact hreal z.re
  have hnr : ∀ z : ℂ, z.im ≠ 0 → (Ψ z).im ≠ 0 := fun z hz him => by
    have h : Ψ (conj z) = Ψ z := by rw [hsym, Complex.conj_eq_iff_im.2 him]
    exact hz (Complex.conj_eq_iff_im.1 (hinj h))
  have hconj : ∀ z : ℂ, z.im < 0 → conj z ∈ upperHalf := fun z hz => by
    show 0 < (conj z).im
    rw [Complex.conj_im]
    linarith
  -- `Ψ(ℍ)` is preconnected and misses `ℝ`
  have hor : Ψ '' upperHalf ⊆ upperHalf ∨ Ψ '' upperHalf ⊆ lowerHalf := by
    refine (isConnected_upperHalf.isPreconnected.image Ψ hc.continuousOn).subset_or_subset
      isOpen_upperHalf isOpen_lowerHalf ?_ ?_
    · exact Set.disjoint_left.2 fun z h₁ h₂ => lt_asymm (show 0 < z.im from h₁) (show z.im < 0 from h₂)
    · rintro _ ⟨z, hz, rfl⟩
      rcases lt_or_gt_of_ne (hnr z (show 0 < z.im from hz).ne') with h | h
      · exact Or.inr h
      · exact Or.inl h
  rcases hor with hU | hU
  · refine subset_antisymm hU fun w hw => ?_
    obtain ⟨z, rfl⟩ := hsurj w
    have hw' : 0 < (Ψ z).im := hw
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h2 : 0 < (Ψ (conj z)).im := hU (mem_image_of_mem Ψ (hconj z h))
      rw [hsym, Complex.conj_im] at h2
      linarith
    · rw [hre z h] at hw'
      exact absurd hw' (lt_irrefl 0)
    · exact ⟨z, h, rfl⟩
  · refine absurd (subset_antisymm hU fun w hw => ?_) (s27u_b_s_not_swap hΨ hs hreal h0 h1)
    obtain ⟨z, rfl⟩ := hsurj w
    have hw' : (Ψ z).im < 0 := hw
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h2 : (Ψ (conj z)).im < 0 := hU (mem_image_of_mem Ψ (hconj z h))
      rw [hsym, Complex.conj_im] at h2
      linarith
    · rw [hre z h] at hw'
      exact absurd hw' (lt_irrefl 0)
    · exact ⟨z, h, rfl⟩

/-- **[U4', stub; COPY] `f^μ` preserves `ℍ`.**  This is S33 `fMuSym_upperHalf` (l.391), verbatim up to the `s27u_`
names.  `f^μ` maps `ℍ` onto `ℍ`, is real on `ℝ`, commutes with `z ↦ z̄`, and is `(1 + k)/(1 - k)`-q.c. on `ℍ` with
dilatation `μ` a.e.

*Why true.*  Proved in S33, axiom-clean; this exact statement is `s27u_probe_U4'` in `U_truth_probe.lean`.
`z ↦ conj f^μ(z̄)` is again a normalized solution, so it is `f^μ` (U4 uniqueness).  A symmetric q.c. self-map of `ℂ`
fixing `0` and `1` maps `ℍ` onto `ℍ`: a swap `ℍ → 𝕃` would make `x ↦ -Re Ψ(x)` increasing (`b4_qs_monotone`), yet
it sends `0 ↦ 0` and `1 ↦ -1`.

*Copy.*  From S33: `bg_dilatation_conj` l.122, `bg_s_symm_conj` l.227, `bg_s_conj_comm` l.243, `bg_s_not_swap` l.271,
`bg_s_image_upperHalf` l.318, `fMuSym_upperHalf` l.391.  All inputs are upstream: S13 `abR_x_isKQC_conj`,
`abR_x_dz_dzbar_conj`, `t1_homeomorph`; S17 `b4_rat_affine_comp`, `b4_qs_monotone`; S05 `isConnected_upperHalf`.

*Estimate.*  ≈ 180 lines (copy). -/
theorem s27u_fSym_upperHalf {μ : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1) (hμ : IsBeltramiCoeff μ upperHalf k) :
    s27u_fSym μ '' upperHalf = upperHalf ∧ (∀ x : ℝ, (s27u_fSym μ x).im = 0) ∧
      (∀ z, s27u_fSym μ (conj z) = conj (s27u_fSym μ z)) ∧ IsKQC (s27u_fSym μ) upperHalf ((1 + k) / (1 - k)) ∧
      ∀ᵐ z ∂(volume.restrict upperHalf), complexDilatation (s27u_fSym μ) z = μ z := by
  obtain ⟨-, hN, hK, huniq⟩ := s27u_sym_spec hk₀ hk hμ
  have hsym : ∀ z, s27u_fSym μ (conj z) = conj (s27u_fSym μ z) := s27u_b_s_conj_comm hN huniq
  obtain ⟨-, hs, h0, h1, hd⟩ := hN
  have hreal : ∀ x : ℝ, (s27u_fSym μ x).im = 0 := fun x => by
    have h := hsym x
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  refine ⟨s27u_b_s_image_upperHalf hK hs h0 h1 hsym, hreal, hsym,
    ac_t_isKQC_restrict hK isOpen_upperHalf (subset_univ _), ?_⟩
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem isOpen_upperHalf.measurableSet] with z hz1 hz2
  rw [hz1, s27u_symExt, ite_eq_right (not_lt.2 (le_of_lt hz2))]

/-- The Möbius map `D z = (i - z)/(i + z) = -C(z)` (`C` the Cayley map), which maps `ℍ` onto `Δ` and `0, 1, ∞` to
`1, i, -1` (the three points fixed by the disc normalization of `IsDiscNormalizedSolution`). -/
def s27v_dmap (z : ℂ) : ℂ := -cayley z

/-- The inverse `D⁻¹ w = C⁻¹(-w) = i(1 - w)/(1 + w)` of `s27v_dmap`, mapping `Δ` onto `ℍ`. -/
def s27v_dinv (w : ℂ) : ℂ := cayleyInv (-w)

/-- The Beltrami coefficient on `Δ` of `D ∘ f^μ ∘ D⁻¹`: `μ(D⁻¹ w) · conj(D⁻¹'(w))/D⁻¹'(w)`, where
`D⁻¹'(w) = -2i/(1 + w)²`, so the factor is `-(1 + w)²/conj((1 + w)²)` (modulus `1`). -/
def s27v_discCoeff (μ : ℂ → ℂ) (w : ℂ) : ℂ := -(μ (s27v_dinv w) * ((1 + w) ^ 2 / conj ((1 + w) ^ 2)))

/-- `D` maps `ℍ` into `Δ`. -/
theorem s27v_dmap_mem {z : ℂ} (hz : 0 < z.im) : s27v_dmap z ∈ unitDisc := by
  have h := cayley_mem_unitDisc hz
  rw [unitDisc, mem_ball_zero_iff] at h ⊢
  rwa [s27v_dmap, norm_neg]

/-- `D⁻¹ (D z) = z` on `ℍ`. -/
theorem s27v_dinv_dmap {z : ℂ} (hz : 0 < z.im) : s27v_dinv (s27v_dmap z) = z := by
  rw [s27v_dinv, s27v_dmap, neg_neg, cayleyInv_cayley hz]

/-- `D⁻¹` maps `Δ` conformally onto `ℍ` (`w ↦ -w`, then the inverse Cayley map). -/
theorem s27v_dinv_conformal : IsConformalOnto s27v_dinv unitDisc upperHalf := by
  have hneg : IsConformalOnto (fun w : ℂ => -w) unitDisc unitDisc := by
    refine ⟨differentiable_neg.differentiableOn, fun a _ b _ h => neg_injective h, ?_⟩
    ext w
    simp only [mem_image, unitDisc, mem_ball_zero_iff]
    exact ⟨fun ⟨v, hv, hvw⟩ => by rw [← hvw, norm_neg]; exact hv, fun hw => ⟨-w, by rwa [norm_neg], neg_neg w⟩⟩
  exact s35a_x_isConformalOnto_cayleyInv.comp hneg

/-- A homeomorphism of `ℂ̄` which agrees with `φ` on `U`, where `φ(U) = V`, is a homeomorphic extension of
`φ : U → V`. -/
theorem s27v_b_isHomeoExtension_of_homeomorph {φ : ℂ → ℂ} {U V : Set ℂ} (E : ExtPlane ≃ₜ ExtPlane)
    (hE : ∀ z ∈ U, E (z : ExtPlane) = ((φ z : ℂ) : ExtPlane)) (himg : φ '' U = V) :
    IsHomeoExtension φ U V E := by
  have h1 : E '' toExt U = toExt V := by
    rw [← himg, toExt, toExt, image_image, image_image]
    exact image_congr hE
  refine ⟨hE, E.continuous.continuousOn, E.injective.injOn, ?_⟩
  rw [E.image_closure, h1]

/-- `D = s27v_dmap` maps `ℍ` conformally onto `Δ` (the Cayley map, then `w ↦ -w`). -/
theorem s27v_b_dmap_conformal : IsConformalOnto s27v_dmap upperHalf unitDisc := by
  have hneg : IsConformalOnto (fun w : ℂ => -w) unitDisc unitDisc := by
    refine ⟨differentiable_neg.differentiableOn, fun a _ b _ h => neg_injective h, ?_⟩
    ext w
    simp only [mem_image, unitDisc, mem_ball_zero_iff]
    exact ⟨fun ⟨v, hv, hvw⟩ => by rw [← hvw, norm_neg]; exact hv, fun hw => ⟨-w, by rwa [norm_neg], neg_neg w⟩⟩
  exact hneg.comp isConformalOnto_cayley

/-- `D (D⁻¹ w) = w` on `Δ`. -/
theorem s27v_b_dmap_dinv {w : ℂ} (hw : w ∈ unitDisc) : s27v_dmap (s27v_dinv w) = w := by
  have hw' : ‖-w‖ < 1 := by rw [norm_neg]; exact mem_ball_zero_iff.1 hw
  rw [s27v_dmap, s27v_dinv, cayley_cayleyInv hw', neg_neg]

/-- The derivative of `D⁻¹ w = i(1 - w)/(1 + w)`: `D⁻¹'(w) = -2i/(1 + w)²` for `w ≠ -1`. -/
theorem s27v_b_hasDerivAt_dinv {w : ℂ} (hw : 1 + w ≠ 0) :
    HasDerivAt s27v_dinv (-2 * I / (1 + w) ^ 2) w := by
  have e : s27v_dinv = fun v => I * (1 - v) / (1 + v) := funext fun v => by
    simp only [s27v_dinv, cayleyInv]
    ring
  rw [e]
  have h := (((hasDerivAt_id' w).const_sub 1).const_mul I).div ((hasDerivAt_id' w).const_add 1) hw
  convert h using 1
  ring

/-- The determinant of `D`, `z ↦ (-z + i)/(z + i)`, is `-2i ≠ 0`. -/
theorem s27v_b_dext_det : (-1 : ℂ) * I - I * 1 ≠ 0 := by
  rw [show (-1 : ℂ) * I - I * 1 = -2 * I by ring]
  exact mul_ne_zero (by norm_num) I_ne_zero

/-- The Möbius homeomorphism `z ↦ (-z + i)/(z + i)` of `ℂ̄` agrees with `D = s27v_dmap` off the pole `-i`. -/
theorem s27v_b_dext_coe {z : ℂ} (hz : z + I ≠ 0) :
    mobiusHomeomorph (-1) I 1 I s27v_b_dext_det (z : ExtPlane) = ((s27v_dmap z : ℂ) : ExtPlane) := by
  rw [mobiusHomeomorph_apply, mobiusExt_coe (by rwa [one_mul])]
  congr 1
  simp only [mobiusFn, s27v_dmap, cayley, one_mul]
  rw [← neg_div]
  congr 1
  ring

/-- The Möbius homeomorphism `z ↦ (-z + i)/(z + i)` of `ℂ̄` sends `∞` to `-1`. -/
theorem s27v_b_dext_infty :
    mobiusHomeomorph (-1) I 1 I s27v_b_dext_det extInf = (((-1 : ℂ) : ℂ) : ExtPlane) := by
  rw [mobiusHomeomorph_apply, mobiusExt_infty_of_ne one_ne_zero, div_one]

/-- The dilatation factor of `D⁻¹`: `conj(D⁻¹'(w))/D⁻¹'(w) = -(1 + w)²/conj((1 + w)²)`. -/
theorem s27v_b_factor {w : ℂ} (hw : 1 + w ≠ 0) :
    conj (-2 * I / (1 + w) ^ 2) / (-2 * I / (1 + w) ^ 2) = -((1 + w) ^ 2 / conj ((1 + w) ^ 2)) := by
  have hq : (1 + w) ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hq' : conj ((1 + w) ^ 2) ≠ 0 := (map_ne_zero _).2 hq
  rw [map_div₀, map_mul, map_neg, Complex.conj_I, map_ofNat]
  field_simp

/-- **[B2, stub] The Cayley transport of `f^μ`.**  For a Beltrami coefficient `μ` on `ℍ` (`‖μ‖∞ ≤ k < 1`), the
conjugate `D ∘ f^μ ∘ D⁻¹` (`D = s27v_dmap`) is the disc-normalized solution for `s27v_discCoeff μ`, which is a Beltrami
coefficient on `Δ` bounded by `k`.

*Why true.*
- `f^μ` maps `ℍ` onto `ℍ` and is `K`-q.c. there (U4', `s27u_fSym_upperHalf`); `D⁻¹ : Δ → ℍ` and `D : ℍ → Δ` are
  conformal; so `D ∘ f^μ ∘ D⁻¹` is a `K`-q.c. self-map of `Δ` (`thm7_1_comp`, `isKQC_one_of_conformal`).
- Dilatation: `μ_{D ∘ h} = μ_h` (`s23_dilatation_comp_left`) and `μ_{W ∘ D⁻¹}(w) = μ_W(D⁻¹ w) conj(D⁻¹')/D⁻¹'`
  (`s23_dilatation_comp_right`), with `D⁻¹'(w) = -2i/(1 + w)²`; `μ_W = μ` a.e. on `ℍ`, pulled back by the conformal
  `D⁻¹` (`s23_c2_ae_pullback`).  `|s27v_discCoeff μ| = |μ ∘ D⁻¹|`, measurable, `≤ k` a.e. on `Δ` (same pullback).
- Boundary map: `F = D̂ ∘ OnePoint.map (f^μ) ∘ D̂⁻¹` (Möbius extensions to `ℂ̄`, `t1_homeomorph`); it extends the map to
  `Δ̄`, maps `Δ̄` onto `Δ̄`, and fixes `1 = D 0`, `i = D 1`, `-1 = D ∞` because `f^μ` fixes `0, 1, ∞`.

*Route/reuse.*  S05 `cayley` (l.6177), `cayleyInv` (l.6180), `isConformalOnto_cayley` (l.6249), `cayley_image_disc`
(l.6139, the `ℂ̄` form); S23 `s35a_x_isConformalOnto_cayleyInv` (l.1596), `s23_dilatation_comp_left/right` (l.154/162),
`s23_c2_ae_pullback` (l.578); S13 `s13x_th_cayleyExt_coe`, `s13x_th_cayleyExt_image` (l.11142/11152, the Cayley map on
`ℂ̄`), `t1_homeomorph` (l.4730); `Lemmas/Mobius` `IsConformalOnto.comp` (l.356), `IsHomeoExtension.comp` (l.362); here
`s27v_dinv_conformal`, `s27v_dmap_mem`, `s27v_dinv_dmap`.

*Walls.*  None.

*Estimate.*  0.3–0.55k lines. -/
theorem s27v_fSym_disc {μ : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1) (hμ : IsBeltramiCoeff μ upperHalf k) :
    IsBeltramiCoeff (s27v_discCoeff μ) unitDisc k ∧
      IsDiscNormalizedSolution (fun w => s27v_dmap (s27u_fSym μ (s27v_dinv w))) (s27v_discCoeff μ) := by
  obtain ⟨-, hN, hgK, -⟩ := s27u_sym_spec hk₀ hk hμ
  obtain ⟨hgU, -, -, hgKU, hgd⟩ := s27u_fSym_upperHalf hk₀ hk hμ
  set g := s27u_fSym μ with hgdef
  set Φ : ℂ → ℂ := fun w => s27v_dmap (g (s27v_dinv w)) with hΦ
  have hD := s27v_b_dmap_conformal
  have hDi := s27v_dinv_conformal
  have hΔo : IsOpen unitDisc := isOpen_ball
  have hdinvK : IsKQC s27v_dinv unitDisc 1 := isKQC_one_of_conformal hΔo hDi
  have hDK : IsKQC s27v_dmap upperHalf 1 := isKQC_one_of_conformal isOpen_upperHalf hD
  have hdinvU : ∀ w ∈ unitDisc, s27v_dinv w ∈ upperHalf := fun w hw => hDi.mapsTo hw
  have hgU' : ∀ z ∈ upperHalf, g z ∈ upperHalf := fun z hz => by
    rw [← hgU]
    exact mem_image_of_mem _ hz
  have h1w : ∀ w ∈ unitDisc, (1 : ℂ) + w ≠ 0 := fun w hw h0 => by
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [show w = -1 by linear_combination h0, norm_neg, norm_one] at hn
    exact lt_irrefl _ hn
  have hgc : Continuous g := continuousOn_univ.1 hgK.2.2.1.1
  -- the image
  have himg : Φ '' unitDisc = unitDisc := by
    have e : Φ '' unitDisc = s27v_dmap '' (g '' (s27v_dinv '' unitDisc)) := by
      simp only [hΦ, image_image]
    rw [e, hDi.2.2, hgU, hD.2.2]
  -- the dilatation
  have hdil : ∀ᵐ w ∂(volume.restrict unitDisc), complexDilatation Φ w = s27v_discCoeff μ w := by
    filter_upwards [s23_c2_ae_pullback hdinvK hDi.2.2.subset hgd,
      ae_restrict_mem hΔo.measurableSet] with w hw hwΔ
    have hz := hdinvU w hwΔ
    have hgz := hgU' _ hz
    have hderiv := s27v_b_hasDerivAt_dinv (h1w w hwΔ)
    have hDat : ∀ u ∈ upperHalf, DifferentiableAt ℂ s27v_dmap u := fun u hu =>
      hD.1.differentiableAt (isOpen_upperHalf.mem_nhds hu)
    have hDiat : ∀ u ∈ unitDisc, DifferentiableAt ℂ s27v_dinv u := fun u hu =>
      hDi.1.differentiableAt (hΔo.mem_nhds hu)
    have hST : ∀ᶠ v in 𝓝 w, s27v_dmap (s27v_dinv v) = v :=
      Filter.eventually_of_mem (hΔo.mem_nhds hwΔ) fun v hv => s27v_b_dmap_dinv hv
    have hTS : ∀ᶠ u in 𝓝 (s27v_dinv w), s27v_dinv (s27v_dmap u) = u :=
      Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hz) fun u hu => s27v_dinv_dmap hu
    have hTS' : ∀ᶠ u in 𝓝 (g (s27v_dinv w)), s27v_dinv (s27v_dmap u) = u :=
      Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hgz) fun u hu => s27v_dinv_dmap hu
    have hR := s23_dilatation_comp_right (g := s27v_dmap ∘ g) hderiv.differentiableAt (hDat _ hz) hST hTS
    have hL := s23_dilatation_comp_left hgc.continuousAt (hDat _ hgz)
      (hDiat _ (hD.mapsTo hgz)) hTS'
    have hΦe : Φ = (s27v_dmap ∘ g) ∘ s27v_dinv := rfl
    rw [hΦe, hR, hL, hw, hderiv.deriv, s27v_b_factor (h1w w hwΔ), s27v_discCoeff, neg_mul_eq_mul_neg]
  -- quasiconformality
  have hs1 : s27v_dinv '' unitDisc ⊆ upperHalf := hDi.2.2.subset
  have hs2 : (g ∘ s27v_dinv) '' unitDisc ⊆ upperHalf := by
    rintro _ ⟨w, hw, rfl⟩
    exact hgU' _ (hdinvU w hw)
  have hΦK : IsKQC Φ unitDisc (1 * ((1 + k) / (1 - k)) * 1) :=
    thm7_1_comp (f₂ := s27v_dmap) (thm7_1_comp hdinvK hgKU hs1) hDK hs2
  refine ⟨⟨((measurable_dzbar Φ).div (measurable_dz Φ)).aestronglyMeasurable.congr hdil, ?_⟩,
    ⟨⟨_, hΦK⟩, himg, hdil, ?_⟩⟩
  · -- the bound
    filter_upwards [s23_c2_ae_pullback hdinvK hDi.2.2.subset hμ.2,
      ae_restrict_mem hΔo.measurableSet] with w hw hwΔ
    have hq : (1 + w) ^ 2 ≠ 0 := pow_ne_zero 2 (h1w w hwΔ)
    rw [s27v_discCoeff, norm_neg, norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hq), mul_one]
    exact hw
  · -- the boundary map `D̂ ∘ ĝ ∘ D̂⁻¹`
    obtain ⟨e, he⟩ := t1_homeomorph hgK hN.2.1
    set Dx := mobiusHomeomorph (-1) I 1 I s27v_b_dext_det with hDx
    have hD0 : Dx ((0 : ℂ) : ExtPlane) = ((1 : ℂ) : ExtPlane) := by
      rw [hDx, s27v_b_dext_coe (by rw [zero_add]; exact I_ne_zero)]
      congr 1
      rw [s27v_dmap, cayley, zero_sub, zero_add, neg_div, div_self I_ne_zero, neg_neg]
    have h1I : (1 : ℂ) + I ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      simp at this
    have hD1 : Dx ((1 : ℂ) : ExtPlane) = (I : ExtPlane) := by
      rw [hDx, s27v_b_dext_coe h1I]
      congr 1
      rw [s27v_dmap, cayley, ← neg_div, div_eq_iff h1I]
      linear_combination (-1 : ℂ) * I_sq
    set E : ExtPlane ≃ₜ ExtPlane := Dx.symm.trans (e.onePointCongr.trans Dx) with hEdef
    have hEa : ∀ p, E p = Dx (OnePoint.map e (Dx.symm p)) := fun p => rfl
    have hEc : ∀ z : ℂ, E (Dx (z : ExtPlane)) = Dx ((g z : ℂ) : ExtPlane) := fun z => by
      rw [hEa, Dx.symm_apply_apply, OnePoint.map_some, he]
    refine ⟨E, s27v_b_isHomeoExtension_of_homeomorph E (fun w hw => ?_) himg, ?_, ?_, ?_⟩
    · have hz := hdinvU w hw
      have h1 := hEc (s27v_dinv w)
      rw [hDx, s27v_b_dext_coe (cayley_den_ne_zero hz), s27v_b_dext_coe (cayley_den_ne_zero (hgU' _ hz)),
        s27v_b_dmap_dinv hw] at h1
      exact h1
    · rw [← hD0, hEc 0, hN.2.2.1]
    · rw [← hD1, hEc 1, hN.2.2.2.1]
    · rw [← s27v_b_dext_infty, hEa, ← hDx, Dx.symm_apply_apply, OnePoint.map_infty]

end Thurston.MS.LZ
