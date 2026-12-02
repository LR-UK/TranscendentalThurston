module

public import Thurston.Cylinder.TeichStretch

@[expose] public section

/-! # The unrotated natural coordinates along the marked Teichmüller ray -/

open Set Filter Function Topology Complex LiZhongQC
open scoped Manifold ComplexConjugate

noncomputable section

namespace Thurston

/-- The affine ray change becomes a scalar homothety after factoring out
the area-preserving stretch. -/
theorem teichStretch_unstretch_neg {k t : ℝ} (hk : k < 1)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) (u : ℂ) :
    teichStretch k (unstretch (-t) u) = (Real.exp t : ℂ) * u := by
  have he : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply Complex.ext
  · rw [teichStretch_re hk, hK, unstretch_re, ← mul_assoc, he, re_ofReal_mul]
  · rw [teichStretch_im hk, unstretch_im, neg_neg, im_ofReal_mul]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A natural parametrisation of the reference differential, stretched in the
original marking, is holomorphic and normalised for the terminal differential
after its area-preserving rescaling. -/
theorem exists_normalised_ray_parameter_deriv {h : X ≃ₜ Y}
    {q : X → ℂ → ℂ} {q' : Y → ℂ → ℂ} {k t : ℝ}
    (hh : IsTeichmullerMap h q q' k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {F : ℂ → X} (hFc : ContinuousAt F 0)
    (hF : AnalyticAt ℂ (fun w => chartAt ℂ (F 0) (F w)) 0)
    (hnat : ∀ᶠ w in 𝓝 (0 : ℂ), q (F 0) (chartAt ℂ (F 0) (F w)) *
      deriv (fun v => chartAt ℂ (F 0) (F v)) w ^ 2 = 1) :
    let p := h (F 0)
    let G := h ∘ F ∘ unstretch (-t)
    ∃ d : ℂ, HasDerivAt (fun w => chartAt ℂ p (G w)) d 0 ∧
      q' p (chartAt ℂ p p) * d ^ 2 = (Real.exp (2 * t) : ℂ) := by
  intro p G
  let p₀ := F 0
  let ψ := fun w => chartAt ℂ p₀ (F w)
  have hzero : unstretch (-t) 0 = 0 := Complex.ext (by simp) (by simp)
  have hG0 : G 0 = p := by simp only [G, p, Function.comp_apply, hzero]
  have hreg : IsRegularPoint q p₀ := by
    intro hq
    have he := hnat.self_of_nhds
    rw [show q (F 0) (chartAt ℂ (F 0) (F 0)) = 0 from hq, zero_mul] at he
    norm_num at he
  obtain ⟨-, ζ, ζ', hζ, hζ', hrel⟩ := hh.regular p₀ hreg
  have hψ := hF.continuousAt.tendsto
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (ζ ∘ ψ) w ^ 2 = 1 := by
    filter_upwards [hψ.eventually hζ.1.eventually_analyticAt, hψ.eventually hζ.2.2.2,
      hF.eventually_analyticAt, hnat] with w h₁ h₂ h₃ h₄
    rw [deriv_comp w h₁.differentiableAt h₃.differentiableAt, mul_pow, h₂]
    exact h₄
  have huni := eq25_3_natural_parameter_unique (φ := fun _ => (1 : ℂ))
    (ζ := ζ ∘ ψ) (ζ₁ := id) (z₀ := 0)
    (AnalyticAt.comp_of_eq hζ.1 hF rfl) analyticAt_id hζ.2.1 rfl hd
    (Eventually.of_forall fun w => by rw [deriv_id, one_pow]) one_ne_zero
  have hsign : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ w in 𝓝 (0 : ℂ), (ζ ∘ ψ) w = σ * w := by
    rcases huni with he | he
    · exact ⟨1, Or.inl rfl, he.mono fun w hw => by simpa only [id_eq, one_mul] using hw⟩
    · exact ⟨-1, Or.inr rfl, he.mono fun w hw => by simpa only [Pi.neg_apply, id_eq, neg_one_mul] using hw⟩
  obtain ⟨σ, hσ, heσ⟩ := hsign
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hus : Tendsto (unstretch (-t)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have h := (continuous_unstretch (-t)).continuousAt (x := (0 : ℂ))
    simpa only [ContinuousAt, hzero] using h
  have hsrc : ∀ᶠ w in 𝓝 (0 : ℂ), F w ∈ (chartAt ℂ p₀).source :=
    hFc.eventually ((chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀))
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), ζ' (chartAt ℂ p (G w)) = σ * (Real.exp t : ℂ) * w := by
    filter_upwards [hus.eventually (hψ.eventually hrel), hus.eventually hsrc, hus.eventually heσ] with w h₁ h₂ h₃
    change ζ' (chartAt ℂ p (h (F (unstretch (-t) w)))) = _
    have hloc : localMapExpr h p₀ (ψ (unstretch (-t) w)) = chartAt ℂ p (h (F (unstretch (-t) w))) := by
      simp only [localMapExpr, ψ, (chartAt ℂ p₀).left_inv h₂, p, p₀]
    rw [← hloc, h₁, show ζ (ψ (unstretch (-t) w)) = σ * unstretch (-t) w from h₃]
    rcases hσ with rfl | rfl
    · simp only [one_mul, teichStretch_unstretch_neg hh.k_lt_one hK]
    · rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, s26_teichStretch_ofReal_mul,
        teichStretch_unstretch_neg hh.k_lt_one hK, mul_assoc]
  let y := chartAt ℂ p p
  let dζ := deriv ζ' y
  have hdζ : dζ ≠ 0 := hζ'.2.2.1
  have hstrict : HasStrictDerivAt ζ' dζ y := hζ'.1.hasStrictDerivAt
  let invζ := HasStrictDerivAt.localInverse ζ' dζ y hstrict hdζ
  have hleft := hstrict.eventually_left_inverse hdζ
  have hGc : ContinuousAt G 0 := h.continuous.continuousAt.comp_of_eq
    (hFc.comp_of_eq (continuous_unstretch (-t)).continuousAt hzero) rfl
  have hχ : Tendsto (fun w => chartAt ℂ p (G w)) (𝓝 0) (𝓝 y) := by
    have ht := (((chartAt ℂ p).continuousAt (hG0.symm ▸ mem_chart_source ℂ p)).comp hGc).tendsto
    change Tendsto ((chartAt ℂ p) ∘ G) (𝓝 0) (𝓝 y)
    change Tendsto ((chartAt ℂ p) ∘ G) (𝓝 0) (𝓝 (chartAt ℂ p (G 0))) at ht
    rwa [hG0] at ht
  let L := fun w : ℂ => σ * (Real.exp t : ℂ) * w
  have hEq : (fun w => chartAt ℂ p (G w)) =ᶠ[𝓝 0] invζ ∘ L := by
    filter_upwards [hχ.eventually hleft, hn] with w h₁ h₂
    change chartAt ℂ p (G w) = invζ (L w)
    rw [show L w = ζ' (chartAt ℂ p (G w)) from h₂.symm]
    exact h₁.symm
  have hLy : L 0 = ζ' y := by
    have h₁ := hn.self_of_nhds
    rw [hG0] at h₁
    exact h₁.symm
  have hL : HasDerivAt L (σ * (Real.exp t : ℂ)) 0 := by
    simpa only [L, id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (σ * (Real.exp t : ℂ))
  have hInv : HasDerivAt invζ dζ⁻¹ (L 0) := hLy.symm ▸ (hstrict.to_localInverse hdζ).hasDerivAt
  refine ⟨dζ⁻¹ * (σ * (Real.exp t : ℂ)), (hInv.comp 0 hL).congr_of_eventuallyEq hEq, ?_⟩
  have hy := hζ'.2.2.2.self_of_nhds
  change dζ ^ 2 = q' p y at hy
  rw [← hy, mul_pow, mul_pow, hσsq, one_mul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hdζ), one_mul]
  norm_cast
  rw [← Real.exp_nat_mul]
  norm_num

end Thurston
