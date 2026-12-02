module

public import Thurston.Levy.TiltedCylinderAffine
public import Thurston.Cylinder.LeafLimit
public import Thurston.Cylinder.CylinderData

@[expose] public section

/-! # Tilted flat cylinder charts under the marked Teichmüller stretch -/

open Set Filter Topology Complex LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

theorem teichStretch_eq_exp_mul_unstretch {k t : ℝ} (hk : k < 1)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) (z : ℂ) :
    teichStretch k z = (Real.exp t : ℂ) * unstretch t z := by
  apply Complex.ext
  · rw [teichStretch_re hk, hK, Complex.mul_re, unstretch_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [teichStretch_im hk, Complex.mul_im, unstretch_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc, exp_mul_exp_neg, one_mul]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A strip whose pullback of q is a constant square becomes a flat
strip for the terminal differential after the affine straightening.
The scalar on the terminal differential fixes the same convention
for vertical strip coordinates. -/
theorem isVerticalCylinderChart_straightened_teichStretch
    {T : X ≃ₜ Y} {q : X → ℂ → ℂ} {q' : Y → ℂ → ℂ} {k t : ℝ}
    (hT : IsTeichmullerMap T q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {F : ℂ → X} {w : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ v ∈ flatStrip w, ContinuousAt F v ∧
      AnalyticAt ℂ (fun z => chartAt ℂ (F v) (F z)) v ∧
      ∀ᶠ z in 𝓝 v, q (F v) (chartAt ℂ (F v) (F z)) *
        deriv (fun z => chartAt ℂ (F v) (F z)) z ^ 2 = c ^ 2) :
    let e := straightenStretchedStripHomeomorph t hc
    let C := (Real.exp t : ℂ) * unstretch t c
    IsVerticalCylinderChart ((-1 / C ^ 2) • q') (T ∘ F ∘ e.symm)
      (stretchedStripHeightFactor t c * w) := by
  intro e C u hu
  let G := T ∘ F ∘ e.symm
  let v := e.symm u
  have hv : v ∈ flatStrip w := by
    rw [← straightenStretchedStrip_image_flatStrip t hc w] at hu
    obtain ⟨z, hz, hzu⟩ := hu
    have he : e z = u := hzu
    exact (e.eq_symm_apply.2 he).subst hz
  let x := F v
  let φ (z : ℂ) := chartAt ℂ x (F z)
  obtain ⟨hFc, hφ, hq⟩ := hF v hv
  have hreg : IsRegularPoint q x := by
    change q x (chartAt ℂ x x) ≠ 0
    intro hz
    have h := hq.self_of_nhds
    change q x (chartAt ℂ x x) * (deriv φ v) ^ 2 = c ^ 2 at h
    rw [hz, zero_mul] at h
    exact (pow_ne_zero 2 hc) h.symm
  obtain ⟨-, ζ, ξ, hζ, hξ, hlocal⟩ := hT.regular x hreg
  have hvφ : Tendsto φ (𝓝 v) (𝓝 (chartAt ℂ x x)) := hφ.continuousAt.tendsto
  have hφζ : AnalyticAt ℂ (ζ ∘ φ) v := AnalyticAt.comp_of_eq hζ.1 hφ rfl
  have hsq : ∀ᶠ z in 𝓝 v, deriv (ζ ∘ φ) z ^ 2 = c ^ 2 := by
    filter_upwards [hvφ.eventually hζ.1.eventually_analyticAt, hvφ.eventually hζ.2.2.2,
      hφ.eventually_analyticAt, hq] with z haz heq hφz hqz
    rw [deriv_comp z haz.differentiableAt hφz.differentiableAt, mul_pow, heq]
    exact hqz
  have hlin : AnalyticAt ℂ (fun z : ℂ => c * z) v := analyticAt_const.mul analyticAt_id
  have hdlin : ∀ᶠ z in 𝓝 v, deriv (fun z : ℂ => c * z) z ^ 2 = c ^ 2 :=
    Eventually.of_forall fun z => by simp [((hasDerivAt_id z).const_mul c).deriv]
  obtain ⟨ε, hε, heq⟩ := natural_eq_sign_add (φ := fun _ => c ^ 2)
    hφζ hlin hsq hdlin (pow_ne_zero 2 hc)
  let b := ζ (φ v) - ε * (c * v)
  have hAff : ∀ᶠ z in 𝓝 v, ζ (φ z) = ε * (c * z) + b := by
    filter_upwards [heq] with z hz
    dsimp only [b, Function.comp_apply] at *
    linear_combination hz
  have hSt (z : ℂ) : unstretch t (c * e.symm z) = unstretch t c * z := by
    have hh : unstretch t (c * e.symm z) / unstretch t c = z := e.apply_symm_apply z
    exact (div_eq_iff (unstretch_ne_zero hc)).1 hh |>.trans (mul_comm _ _)
  have hTeich (z : ℂ) : teichStretch k (ε * (c * e.symm z) + b) = ε * C * z + teichStretch k b := by
    rw [teichStretch_add hT.k_lt_one]
    congr 1
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, teichStretch_eq_exp_mul_unstretch hT.k_lt_one hK, hSt]
      exact (mul_assoc _ _ _).symm
    · have hneg (z : ℂ) : unstretch t (-z) = -unstretch t z := by exact Complex.ext (by simp) (by simp)
      rw [neg_one_mul, neg_one_mul, teichStretch_eq_exp_mul_unstretch hT.k_lt_one hK, hneg, hSt]
      ring
  have hvT : Tendsto e.symm (𝓝 u) (𝓝 v) := e.symm.continuous.continuousAt.tendsto
  have hsrc : ∀ᶠ z in 𝓝 v, F z ∈ (chartAt ℂ x).source :=
    hFc.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  let L (z : ℂ) := ε * C * z + teichStretch k b
  let ψ (z : ℂ) := chartAt ℂ (T x) (G z)
  have hψξ : ξ ∘ ψ =ᶠ[𝓝 u] L := by
    filter_upwards [hvT.eventually hAff, hvT.eventually hsrc, (hvφ.comp hvT).eventually hlocal]
      with z hz hzsrc hzlocal
    have hProj : localMapExpr T x (φ (e.symm z)) = ψ z := by
      unfold localMapExpr φ ψ G
      simp only [Function.comp_apply]
      rw [(chartAt ℂ x).left_inv hzsrc]
    change ξ (localMapExpr T x (φ (e.symm z))) = teichStretch k (ζ (φ (e.symm z))) at hzlocal
    rw [hProj, hz, hTeich] at hzlocal
    exact hzlocal
  have hGc : ContinuousAt G u :=
    T.continuous.continuousAt.comp (ContinuousAt.comp_of_eq hFc e.symm.continuous.continuousAt rfl)
  have hψc : ContinuousAt ψ u :=
    ContinuousAt.comp_of_eq ((chartAt ℂ (T x)).continuousAt (mem_chart_source ℂ _)) hGc rfl
  have hξne := hξ.2.2.1
  let J := hξ.1.hasStrictDerivAt.localInverse ξ (deriv ξ (chartAt ℂ (T x) (T x)))
    (chartAt ℂ (T x) (T x)) hξne
  have hJ : AnalyticAt ℂ J (ξ (ψ u)) := hξ.1.analyticAt_localInverse hξne
  have hJleft := hξ.1.hasStrictDerivAt.eventually_left_inverse hξne
  have hΨ : ψ =ᶠ[𝓝 u] J ∘ L := by
    filter_upwards [hψc.tendsto.eventually hJleft, hψξ] with z h₁ h₂
    change ψ z = J (L z)
    rw [← h₂]
    exact h₁.symm
  have hL : AnalyticAt ℂ L u := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hψa := (AnalyticAt.comp_of_eq hJ hL hψξ.self_of_nhds.symm).congr hΨ.symm
  refine ⟨hGc, hψa, ?_⟩
  have hC : C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne') (unstretch_ne_zero hc)
  have hD (z : ℂ) : deriv L z = ε * C :=
    (((hasDerivAt_id z).const_mul (ε * C)).add_const _).deriv.trans (mul_one _)
  filter_upwards [hψa.eventually_analyticAt, hψc.tendsto.eventually hξ.1.eventually_analyticAt,
    hψc.tendsto.eventually hξ.2.2.2, eventually_eventually_nhds.2 hψξ]
    with z hzψ hzξ hzq hzL
  change ξ ∘ ψ =ᶠ[𝓝 z] L at hzL
  have hDer := hzL.deriv_eq
  rw [deriv_comp z hzξ.differentiableAt hzψ.differentiableAt, hD] at hDer
  have hh := congrArg (fun z : ℂ => z ^ 2) hDer
  change (deriv ξ (ψ z) * deriv ψ z) ^ 2 = (ε * C) ^ 2 at hh
  have hε₂ : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [mul_pow, hzq, mul_pow, hε₂, one_mul] at hh
  change (-1 / C ^ 2) * q' (T x) (ψ z) * deriv ψ z ^ 2 = -1
  rw [mul_assoc, hh, div_mul_cancel₀ _ (pow_ne_zero 2 hC)]

end Thurston
