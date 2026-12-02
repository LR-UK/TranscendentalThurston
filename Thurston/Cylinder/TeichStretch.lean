module

public import Thurston.Cylinder.Stretch
public import LiZhongQC.Ch07.S26_TeichmullerUniqueness

@[expose] public section

/-! # Stretched cylinders are holomorphic for a Teichmüller map (Stage 5, option (c))

Li–Zhong's Teichmüller map `f` with constant `k` is, in natural parameters near regular points,
`teichStretch k : x + iy ↦ Kx + iy`, `K = (1+k)/(1-k)` (`IsTeichmullerMap.regular`). Put
`K = e^{2t}`.

* `teichStretch_re`, `teichStretch_im`: `teichStretch k` is `x + iy ↦ Kx + iy`.
* `teichStretch_unstretch`: for `σ = ±1`,
  `teichStretch k (σ i · unstretch t u + c) = σ i e^t u + teichStretch k c`. In the rotated
  cylinder coordinate the stretch is complex-affine.
* `mdifferentiableAt_teich_stretch`: let `F` be a vertical cylinder chart of `q` near
  `v₀ = unstretch t u₀`, i.e. its chart expression `ψ` satisfies `ψ^* q = -dv²`. Then
  `f ∘ F ∘ unstretch t` is holomorphic at `u₀`. This discharges the option (c) hypothesis `hG` of
  `ConfAnnulus.stretch` and `tsum_le_exp_markedMod_stretch` for Li–Zhong Teichmüller maps.

**Proof of the last statement.** `h = ζ ∘ ψ`, for a natural parameter `ζ` of `q` at `F v₀`, has
`h'² = -1`. By uniqueness of natural parameters (Li–Zhong (25.3)), `h = σ i (v - v₀) + h(v₀)` near
`v₀`. Composing with `f` in natural parameters gives `ζ' ∘ chart ∘ (f ∘ F ∘ unstretch t) = L`, with
`L` complex-affine. `ζ'` has nonzero derivative, so the chart expression is `ζ'⁻¹ ∘ L` near `u₀`,
which is holomorphic.
-/

open Set Filter Topology Complex LiZhongQC
open scoped Manifold ComplexConjugate

noncomputable section

namespace Thurston

theorem teichStretch_re {k : ℝ} (hk : k < 1) (ζ : ℂ) :
    (teichStretch k ζ).re = (1 + k) / (1 - k) * ζ.re := by
  have h1 : (1 - k : ℝ) ≠ 0 := by linarith
  have e : teichStretch k ζ = (ζ + k * conj ζ) / ((1 - k : ℝ) : ℂ) := by
    unfold teichStretch; push_cast; rfl
  rw [e, div_ofReal_re]
  simp only [add_re, re_ofReal_mul, conj_re]
  field_simp
  try ring

theorem teichStretch_im {k : ℝ} (hk : k < 1) (ζ : ℂ) : (teichStretch k ζ).im = ζ.im := by
  have h1 : (1 - k : ℝ) ≠ 0 := by linarith
  have e : teichStretch k ζ = (ζ + k * conj ζ) / ((1 - k : ℝ) : ℂ) := by
    unfold teichStretch; push_cast; rfl
  rw [e, div_ofReal_im]
  simp only [add_im, im_ofReal_mul, conj_im]
  field_simp
  try ring

theorem teichStretch_add {k : ℝ} (hk : k < 1) (a b : ℂ) :
    teichStretch k (a + b) = teichStretch k a + teichStretch k b := by
  apply Complex.ext
  · simp only [teichStretch_re hk, add_re]; ring
  · simp only [teichStretch_im hk, add_im]

/-- **In the rotated cylinder coordinate the Teichmüller stretch is complex-affine.** -/
theorem teichStretch_unstretch {k t : ℝ} (hk : k < 1)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (u c : ℂ) :
    teichStretch k (σ * I * unstretch t u + c) = σ * I * Real.exp t * u + teichStretch k c := by
  rw [teichStretch_add hk]
  congr 1
  have he2 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  rcases hσ with rfl | rfl
  · apply Complex.ext
    · rw [teichStretch_re hk, hK]
      simp only [one_mul, mul_re, I_re, I_im, unstretch_re, unstretch_im, zero_mul, one_mul,
        zero_sub, ofReal_re, ofReal_im, mul_im, mul_zero, sub_zero, add_zero]
      rw [← he2]; ring
    · rw [teichStretch_im hk]
      simp only [one_mul, mul_re, mul_im, I_re, I_im, unstretch_re, unstretch_im, zero_mul,
        one_mul, zero_add, ofReal_re, ofReal_im, mul_zero, sub_zero, add_zero]
  · apply Complex.ext
    · rw [teichStretch_re hk, hK]
      simp only [neg_mul, one_mul, neg_re, mul_re, I_re, I_im, unstretch_re, unstretch_im,
        zero_mul, zero_sub, ofReal_re, ofReal_im, mul_im, mul_zero, sub_zero, add_zero, neg_neg,
        neg_im]
      rw [← he2]; ring
    · rw [teichStretch_im hk]
      simp only [neg_mul, one_mul, neg_re, neg_im, mul_re, mul_im, I_re, I_im, unstretch_re,
        unstretch_im, zero_mul, zero_add, ofReal_re, ofReal_im, mul_zero, sub_zero, add_zero]

theorem unstretch_eq (t : ℝ) (ζ : ℂ) :
    unstretch t ζ = ((Real.exp t * ζ.re : ℝ) : ℂ) + ((Real.exp (-t) * ζ.im : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp only [unstretch_re, unstretch_im, add_re, add_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]

theorem continuous_unstretch (t : ℝ) : Continuous (unstretch t) := by
  have : unstretch t = fun ζ : ℂ =>
      ((Real.exp t * ζ.re : ℝ) : ℂ) + ((Real.exp (-t) * ζ.im : ℝ) : ℂ) * I := by
    funext ζ; exact unstretch_eq t ζ
  rw [this]; fun_prop

section Surface

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] {S₁ : Type*}
  [TopologicalSpace S₁] [ChartedSpace ℂ S₁]

/-- **Stretched cylinder charts are holomorphic for a Teichmüller map with `K = e^{2t}`.** -/
theorem mdifferentiableAt_teich_stretch {f : S₀ ≃ₜ S₁} {q : S₀ → ℂ → ℂ} {q' : S₁ → ℂ → ℂ}
    {k t : ℝ} (hf : IsTeichmullerMap f q q' k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {F : ℂ → S₀} {u₀ : ℂ} (hFc : ContinuousAt F (unstretch t u₀))
    (hψ : AnalyticAt ℂ (fun v => chartAt ℂ (F (unstretch t u₀)) (F v)) (unstretch t u₀))
    (hnat : ∀ᶠ v in 𝓝 (unstretch t u₀),
      q (F (unstretch t u₀)) (chartAt ℂ (F (unstretch t u₀)) (F v)) *
        deriv (fun v => chartAt ℂ (F (unstretch t u₀)) (F v)) v ^ 2 = -1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ F ∘ unstretch t) u₀ := by
  set v₀ := unstretch t u₀ with hv₀
  set p := F v₀ with hp
  set ψ : ℂ → ℂ := fun v => chartAt ℂ p (F v) with hψdef
  have hk := hf.k_lt_one
  have hreg : IsRegularPoint q p := by
    intro h0
    have := hnat.self_of_nhds
    rw [h0, zero_mul] at this
    norm_num at this
  obtain ⟨-, ζ, ζ', hζ, hζ', heq⟩ := hf.regular p hreg
  have hψt : Tendsto ψ (𝓝 v₀) (𝓝 (chartAt ℂ p p)) := hψ.continuousAt.tendsto
  have hd : ∀ᶠ v in 𝓝 v₀, deriv (ζ ∘ ψ) v ^ 2 = -1 := by
    filter_upwards [hψt.eventually hζ.1.eventually_analyticAt, hψt.eventually hζ.2.2.2,
      hψ.eventually_analyticAt, hnat] with v h1 h2 h3 h4
    rw [deriv_comp v h1.differentiableAt h3.differentiableAt, mul_pow, h2]
    exact h4
  have hh : AnalyticAt ℂ (ζ ∘ ψ) v₀ := AnalyticAt.comp_of_eq hζ.1 hψ rfl
  have hI : ∀ z : ℂ, deriv (fun v => I * (v - v₀)) z = I := fun z => by
    have := ((hasDerivAt_id z).sub_const v₀).const_mul I
    simp [this.deriv]
  have huniq := eq25_3_natural_parameter_unique (φ := fun _ => (-1 : ℂ))
    (ζ := fun v => (ζ ∘ ψ) v - (ζ ∘ ψ) v₀) (ζ₁ := fun v => I * (v - v₀)) (z₀ := v₀)
    (hh.sub analyticAt_const) (by fun_prop) (by simp) (by simp)
    (by filter_upwards [hd] with v hv; rw [deriv_sub_const]; exact hv)
    (Eventually.of_forall fun z => by rw [hI, I_sq]) (by norm_num)
  have hσ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ v in 𝓝 v₀, (ζ ∘ ψ) v = σ * I * v + ((ζ ∘ ψ) v₀ - σ * I * v₀) := by
    rcases huniq with h | h
    · exact ⟨1, Or.inl rfl, by filter_upwards [h] with v hv; linear_combination hv⟩
    · exact ⟨-1, Or.inr rfl, by filter_upwards [h] with v hv; linear_combination hv⟩
  obtain ⟨σ, hσ1, hσ⟩ := hσ
  set c := (ζ ∘ ψ) v₀ - σ * I * v₀ with hc
  set G := f ∘ F ∘ unstretch t with hGdef
  have hus : Tendsto (unstretch t) (𝓝 u₀) (𝓝 v₀) := (continuous_unstretch t).continuousAt.tendsto
  have hFsrc : ∀ᶠ v in 𝓝 v₀, F v ∈ (chartAt ℂ p).source :=
    hFc.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  have heq' : ∀ᶠ v in 𝓝 v₀, ζ' (localMapExpr f p (ψ v)) = teichStretch k (ζ (ψ v)) :=
    hψt.eventually heq
  have hloc : ∀ v, F v ∈ (chartAt ℂ p).source →
      localMapExpr f p (ψ v) = chartAt ℂ (f p) (f (F v)) := by
    intro v hv
    simp only [localMapExpr, hψdef]
    rw [(chartAt ℂ p).left_inv hv]
  set L : ℂ → ℂ := fun u => σ * I * Real.exp t * u + teichStretch k c with hL
  have hkey : ∀ᶠ u in 𝓝 u₀, ζ' (chartAt ℂ (f p) (G u)) = L u := by
    filter_upwards [hus.eventually heq', hus.eventually hFsrc, hus.eventually hσ] with u h1 h2 h3
    show ζ' (chartAt ℂ (f p) (f (F (unstretch t u)))) = L u
    rw [← hloc _ h2, h1]
    show teichStretch k ((ζ ∘ ψ) (unstretch t u)) = L u
    rw [h3, teichStretch_unstretch hk hK hσ1]
  set z₁ := chartAt ℂ (f p) (f p) with hz₁
  have hs : HasStrictDerivAt ζ' (deriv ζ' z₁) z₁ := hζ'.1.hasStrictDerivAt
  have hne : deriv ζ' z₁ ≠ 0 := hζ'.2.2.1
  set g := HasStrictDerivAt.localInverse ζ' (deriv ζ' z₁) z₁ hs hne with hg
  have hleft := hs.eventually_left_inverse hne
  have hginv := hs.to_localInverse hne
  have hGc : ContinuousAt G u₀ :=
    f.continuous.continuousAt.comp (ContinuousAt.comp_of_eq hFc (continuous_unstretch t).continuousAt rfl)
  have hchart : ContinuousAt (chartAt ℂ (f p)) (G u₀) :=
    (chartAt ℂ (f p)).continuousAt (mem_chart_source ℂ (f p))
  have hcG : Tendsto (fun u => chartAt ℂ (f p) (G u)) (𝓝 u₀) (𝓝 z₁) := (hchart.comp hGc).tendsto
  have heqf : (fun u => chartAt ℂ (f p) (G u)) =ᶠ[𝓝 u₀] g ∘ L := by
    filter_upwards [hcG.eventually hleft, hkey] with u h1 h2
    show _ = g (L u)
    rw [← h2]; exact h1.symm
  have hLu₀ : L u₀ = ζ' z₁ := hkey.self_of_nhds.symm
  have hdiff : DifferentiableAt ℂ (g ∘ L) u₀ := by
    have hLd : DifferentiableAt ℂ L u₀ := by simp only [hL]; fun_prop
    refine DifferentiableAt.comp u₀ ?_ hLd
    rw [hLu₀]; exact hginv.hasDerivAt.differentiableAt
  rw [mdifferentiableAt_iff_target]
  refine ⟨hGc, ?_⟩
  have hd' : DifferentiableAt ℂ (fun u => chartAt ℂ (f p) (G u)) u₀ :=
    hdiff.congr_of_eventuallyEq heqf
  have e : (extChartAt 𝓘(ℂ) (G u₀) ∘ G) = fun u => chartAt ℂ (f p) (G u) := by
    funext u; simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id]; rfl
  rw [e]
  exact hd'.mdifferentiableAt

end Surface

end Thurston
