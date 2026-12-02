module

public import Thurston.Cylinder.CylinderCircle
public import Thurston.Foliation.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # Winding of essential loops in a flat cylinder (L6(g))

If an essential loop `γ` of `Y` lies in a flat cylinder and `f : ℝ → strip` lifts
`θ ↦ γ(e^{iθ})`, then `f(θ + 2π) = f θ + mℓ` for a fixed `m ≠ 0`: the period defect is locally
constant (it lies in `ℓℤ`), and if it were `0` the lift would descend to the circle and `γ` would be
null-homotopic through the convex strip.

* `FlatCylChart.exists_strip_lift_real`, `FlatCylChart.exists_winding`,
  `one_le_lintegral_annulusCoeff_of_essential`, `one_le_lintegral_annulusCoeff_of_essential_mem`.
-/

open Set Filter Topology MeasureTheory LiZhongQC

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]


/-- **Strip lifts of real-parametrised curves in a flat cylinder**: as `exists_strip_lift`, with
domain `ℝ` (simply connected), for the loops `θ ↦ γ(e^{iθ})` of the limit argument. -/
theorem FlatCylChart.exists_strip_lift_real {q : Y → ℂ → ℂ} (D : FlatCylChart q) (γ : C(ℝ, Y))
    (hγ : ∀ t, γ t ∈ D.F '' flatStrip D.w) :
    ∃ f : C(ℝ, ℂ), (∀ t, f t ∈ flatStrip D.w) ∧ ∀ t, D.F (f t) = γ t := by
  haveI : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  set E := D.annulus with hE
  set A := LiZhongQC.annulus E.r₁ E.r₂ with hA
  have hAo : IsOpen A := LiZhongQC.isOpen_annulus _ _
  have heimg : D.F '' flatStrip D.w = E.e '' A := by rw [← D.image_annulus]; rfl
  have hec : ContinuousOn E.e A := fun z hz => (E.holo z hz).continuousAt.continuousWithinAt
  have hγA : ∀ t, γ t ∈ E.e '' A := fun t => heimg ▸ hγ t
  set g := Function.invFunOn E.e A with hg
  have hgc : ContinuousOn g (E.e '' A) := continuousOn_invFunOn_of_injOn hAo hec E.inj
  have hgA : ∀ t, g (γ t) ∈ A := fun t => Function.invFunOn_mem (hγA t)
  have hge : ∀ t, E.e (g (γ t)) = γ t := fun t => Function.invFunOn_eq (hγA t)
  have hβc : Continuous fun t => g (γ t) := hgc.comp_continuous γ.continuous hγA
  have hne : ∀ t, g (γ t) ≠ 0 := fun t =>
    norm_pos_iff.1 ((le_of_lt E.pos).trans_lt (hgA t).1)
  set β : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨g (γ t), hne t⟩, hβc.subtype_mk _⟩ with hβ
  have h0 : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      (Complex.log (g (γ 0))) = β 0 :=
    Subtype.ext (Complex.exp_log (hne 0))
  obtain ⟨Λ, -, hΛl⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts β 0 _ h0).exists
  have hexp : ∀ t, Complex.exp (Λ t) = g (γ t) := fun t =>
    congrArg Subtype.val (congrFun hΛl t)
  refine ⟨⟨fun t => D.ℓ * Λ t / (2 * Real.pi * Complex.I), by fun_prop⟩, fun t => ?_, fun t => ?_⟩
  · exact (D.strip_of_log (Λ t) (by rw [hexp]; exact hgA t)).1
  · have := (D.strip_of_log (Λ t) (by rw [hexp]; exact hgA t)).2
    show D.F (D.ℓ * Λ t / (2 * Real.pi * Complex.I)) = γ t
    rw [this, hexp, hge]
/-- A strip lift winds if it represents an essential loop in a comparison space.
The comparison space can be the punctured surface containing the cylinder. -/
theorem FlatCylChart.exists_winding_of_essential_map {q : Y → ℂ → ℂ} (D : FlatCylChart q)
    (γ : C(Circle, Y)) {f : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ θ, f θ ∈ flatStrip D.w ∧ D.F (f θ) = γ (Circle.exp θ))
    {Z : Type*} [TopologicalSpace Z] {γ' : C(Circle, Z)} (hess : IsEssentialLoop γ')
    (P : C(flatStrip D.w, Z)) (hP : ∀ θ, P ⟨f θ, (hfs θ).1⟩ = γ' (Circle.exp θ)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ θ, f (θ + 2 * Real.pi) = f θ + m * D.ℓ := by
  -- the period defect lies in `ℓℤ`
  have hM : ∀ θ, ∃ m : ℤ, f (θ + 2 * Real.pi) = f θ + m * D.ℓ := fun θ => by
    have h := D.inj (f θ) (hfs θ).1 (f (θ + 2 * Real.pi)) (hfs _).1 (by
      rw [(hfs θ).2, (hfs _).2, Circle.exp_add, Circle.exp_two_pi, mul_one])
    exact h
  choose M hMeq using hM
  -- it is locally constant
  have hloc : IsLocallyConstant M := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    set g : ℝ → ℂ := fun θ' => f (θ' + 2 * Real.pi) - f θ' with hg
    have hgc : Continuous g := by fun_prop
    filter_upwards [hgc.continuousAt.eventually (Metric.ball_mem_nhds (g θ) D.hℓ)] with θ' h
    have e : ∀ t, g t = M t * D.ℓ := fun t => by simp only [hg]; rw [hMeq t]; ring
    rw [dist_eq_norm, e, e, ← sub_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg D.hℓ.le] at h
    have h1 : ‖((M θ' : ℂ) - M θ)‖ < 1 := by
      by_contra hc; push Not at hc; nlinarith [D.hℓ]
    have h2 : |M θ' - M θ| < 1 := by
      have : ((M θ' : ℂ) - M θ) = ((M θ' - M θ : ℤ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_intCast] at h1
      exact_mod_cast h1
    have := Int.abs_lt_one_iff.1 h2
    omega
  refine ⟨M 0, fun h0 => ?_, fun θ => by rw [hMeq θ, hloc.apply_eq_of_preconnectedSpace θ 0]⟩
  -- otherwise `f` is `2π`-periodic and descends to the circle
  have hp : Function.Periodic f (2 * Real.pi) := fun θ => by
    rw [hMeq θ, hloc.apply_eq_of_preconnectedSpace θ 0, h0]; simp
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  let f' : C(ℝ, flatStrip D.w) := ⟨fun θ => ⟨f θ, (hfs θ).1⟩, hf.subtype_mk _⟩
  have hfac : Function.FactorsThrough f' Circle.exp := fun a b hab => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    apply Subtype.ext
    show f a = f b
    rw [hm]
    simpa [mul_comm] using (hp.int_mul m) b
  let fbar := hq.lift f' hfac
  have hfbar : ∀ t, fbar (Circle.exp t) = f' t := fun t =>
    DFunLike.congr_fun (hq.lift_comp f' hfac) t
  have heq : P.comp fbar = γ' := by
    ext z
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    change P (fbar (Circle.exp t)) = _
    rw [hfbar]
    exact hP t
  have hne : (flatStrip D.w).Nonempty :=
    ⟨(D.w / 2 : ℝ) * Complex.I, by
      show 0 < ((D.w / 2 : ℝ) * Complex.I).im ∧ ((D.w / 2 : ℝ) * Complex.I).im < D.w
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
        mul_zero, mul_one, add_zero]
      constructor <;> linarith [D.hw]⟩
  have : ContractibleSpace (flatStrip D.w) := (convex_flatStrip D.w).contractibleSpace hne
  have hn : (P.comp fbar).Nullhomotopic := by
    simpa using ((id_nullhomotopic (flatStrip D.w)).comp_left fbar).comp_right P
  rw [heq] at hn
  obtain ⟨y, hy⟩ := hn
  exact hess y hy


/-- **An essential loop in a flat cylinder winds.** -/
theorem FlatCylChart.exists_winding {q : Y → ℂ → ℂ} (D : FlatCylChart q) (γ : C(Circle, Y))
    (hess : IsEssentialLoop γ) {f : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ θ, f θ ∈ flatStrip D.w ∧ D.F (f θ) = γ (Circle.exp θ)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ θ, f (θ + 2 * Real.pi) = f θ + m * D.ℓ := by
  have hDc : ContinuousOn D.F (flatStrip D.w) := fun v hv => (D.vert v hv).1.continuousWithinAt
  let P : C(flatStrip D.w, Y) :=
    ⟨fun v => D.F v, continuousOn_iff_continuous_domRestrict.1 hDc⟩
  exact D.exists_winding_of_essential_map γ hf hfs hess P fun θ => (hfs θ).2


open scoped Manifold ContDiff ENNReal in
/-- **An essential loop in a cylinder has `ρ_A`-length at least one** (L6(g), exact constants): for
a parametrisation `c` of the loop with a continuous strip lift in the `j`-th cylinder, locally
absolutely continuous in charts (e.g. an a.e. circle), `1 ≤ ∫_{(0, 2π]} ρ_A(c) |c'|`. -/
theorem one_le_lintegral_annulusCoeff_of_essential [IsManifold 𝓘(ℂ) ω Y] {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    (γ : C(Circle, Y)) (hess : IsEssentialLoop γ)
    {F : ℂ → Y} {c f : ℝ → ℂ} (hc : Continuous c) (hcd : ∀ θ, DifferentiableAt ℝ c θ)
    (hγ : ∀ θ, γ (Circle.exp θ) = F (c θ))
    (hf : Continuous f) (hfs : ∀ θ, f θ ∈ flatStrip (D j).w ∧ (D j).F (f θ) = F (c θ))
    (hFc : ∀ θ, ContinuousAt F (c θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ)) :
    1 ≤ ∫⁻ r in Ioc 0 (2 * Real.pi), annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  obtain ⟨m, hm, hper⟩ := (D j).exists_winding γ hess hf
    (fun θ => ⟨(hfs θ).1, by rw [(hfs θ).2, hγ]⟩)
  exact one_le_lintegral_annulusCoeff_of_winding D j hlaw hc hcd hf hfs hFc hloc hd
    (by positivity) hm (by simpa using hper 0)

open scoped Manifold ContDiff ENNReal in
/-- **An essential loop inside a cylinder has `ρ_A`-length at least one** (L6(g)), with the strip
lift constructed (`FlatCylChart.exists_strip_lift_real`): only `F ∘ c ⊆ F_j(strip)` is assumed. -/
theorem one_le_lintegral_annulusCoeff_of_essential_mem [IsManifold 𝓘(ℂ) ω Y] {q : Y → ℂ → ℂ}
    {ι : Type*} (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    (γ : C(Circle, Y)) (hess : IsEssentialLoop γ)
    {F : ℂ → Y} {c : ℝ → ℂ} (hc : Continuous c) (hcd : ∀ θ, DifferentiableAt ℝ c θ)
    (hγ : ∀ θ, γ (Circle.exp θ) = F (c θ))
    (hmem : ∀ θ, F (c θ) ∈ (D j).F '' flatStrip (D j).w)
    (hFc : ∀ θ, ContinuousAt F (c θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ)) :
    1 ≤ ∫⁻ r in Ioc 0 (2 * Real.pi), annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  have hFcc : Continuous fun θ => F (c θ) :=
    continuous_iff_continuousAt.2 fun θ => (hFc θ).comp hc.continuousAt
  obtain ⟨f, hfs, hfF⟩ := (D j).exists_strip_lift_real ⟨fun θ => F (c θ), hFcc⟩ hmem
  exact one_le_lintegral_annulusCoeff_of_essential D j hlaw γ hess hc hcd hγ f.continuous
    (fun θ => ⟨hfs θ, hfF θ⟩) hFc hloc hd
open scoped Manifold ContDiff ENNReal in
/-- The same cylinder bound when essentiality is taken in a subspace containing the cylinder. -/
theorem one_le_lintegral_annulusCoeff_of_essential_mem_subspace [IsManifold 𝓘(ℂ) ω Y] {q : Y → ℂ → ℂ}
    {ι : Type*} (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {U : Set Y} (hDU : (D j).F '' flatStrip (D j).w ⊆ U)
    (γ : C(Circle, U)) (hess : IsEssentialLoop γ)
    {F : ℂ → Y} {c : ℝ → ℂ} (hc : Continuous c) (hcd : ∀ θ, DifferentiableAt ℝ c θ)
    (hγ : ∀ θ, (γ (Circle.exp θ) : Y) = F (c θ))
    (hmem : ∀ θ, F (c θ) ∈ (D j).F '' flatStrip (D j).w)
    (hFc : ∀ θ, ContinuousAt F (c θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ))
    (a : ℝ) : 1 ≤ ∫⁻ r in Ioc a (a + 2 * Real.pi), annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  have hFcc : Continuous fun θ => F (c θ) :=
    continuous_iff_continuousAt.2 fun θ => (hFc θ).comp hc.continuousAt
  obtain ⟨f, hfs, hfF⟩ := (D j).exists_strip_lift_real ⟨fun θ => F (c θ), hFcc⟩ hmem
  let Γ : C(Circle, Y) := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y)).comp γ
  have hfs' (θ : ℝ) : f θ ∈ flatStrip (D j).w ∧ (D j).F (f θ) = Γ (Circle.exp θ) :=
    ⟨hfs θ, (hfF θ).trans (hγ θ).symm⟩
  have hDc : ContinuousOn (D j).F (flatStrip (D j).w) :=
    fun v hv => ((D j).vert v hv).1.continuousWithinAt
  let P : C(flatStrip (D j).w, U) :=
    ⟨fun v => ⟨(D j).F v, hDU ⟨v, v.2, rfl⟩⟩,
      (continuousOn_iff_continuous_domRestrict.1 hDc).subtype_mk _⟩
  obtain ⟨m, hm, hper⟩ := (D j).exists_winding_of_essential_map Γ f.continuous hfs' hess P
    fun θ => Subtype.ext (hfs' θ).2
  exact one_le_lintegral_annulusCoeff_of_winding D j hlaw hc hcd f.continuous
    (fun θ => ⟨hfs θ, hfF θ⟩) hFc hloc hd (by linarith [Real.pi_pos]) hm (hper a)

end Thurston
