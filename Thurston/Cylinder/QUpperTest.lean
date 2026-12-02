module

public import Thurston.Cylinder.AnnulusArea
public import Thurston.Cylinder.UpperTest

@[expose] public section

/-! # The single-class upper test for the metric `|q|^{1/2}` (Stage 5.2)

* `pbQD_self_eq`, `continuousOn_pbQD_self`: `z ↦ (e^* q)(z)` (in the coordinate `z` of `ℂ`) does
  not depend on the base chart and is continuous on the domain of `e`.
* `qDensity q e z = |e^* q (z)|^{1/2}`: the pullback of the metric `|q|^{1/2}|dz|`.
* `curveMod_mul_sq_le_quadDiffNorm`: suppose that for every embedded annulus `A` of class `γ`
  almost every circle has `|q|^{1/2}`-length at least `L`. Then `Mod(γ) L² ≤ ‖q‖`. This combines
  `curveMod_mul_sq_le` with the area bound `lintegral_pbQD_le_quadDiffNorm`.
-/

universe v

open Set Filter Function MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ENNReal Real

noncomputable section

namespace Thurston

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

theorem chartAt_complex (w : ℂ) : chartAt ℂ w = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq

/-- `e^* q` in the coordinate of `ℂ` does not depend on the base chart. -/
theorem pbQD_self_eq {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) {z₀ w : ℂ} (hw : w ∈ U)
    (hwc : e w ∈ (chartAt ℂ (e z₀)).source) : pbQD q e w w = pbQD q e z₀ w := by
  have hec : ContinuousOn e U := fun z hz => (hed z hz).continuousAt.continuousWithinAt
  have hwU : w ∈ pbDom e U w :=
    mem_pbDom_iff.2 ⟨by simp [chartAt_complex], by simpa [chartAt_complex] using hw,
      by simpa [chartAt_complex] using mem_chart_source ℂ (e w)⟩
  have h := pbQD_law hq hU hec hed (p := z₀) (p' := w) hwU (by simp [chartAt_complex])
    (by simpa [chartAt_complex] using hwc)
  have htr : chartTransition z₀ w = id := by
    funext u; simp [chartTransition, chartAt_complex]
  rw [h, htr, deriv_id, one_pow, mul_one]
  rfl

theorem continuousOn_pbQD_self {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    ContinuousOn (fun z => pbQD q e z z) U := by
  intro z₀ hz₀
  have hec : ContinuousOn e U := fun z hz => (hed z hz).continuousAt.continuousWithinAt
  have hN : U ∩ e ⁻¹' (chartAt ℂ (e z₀)).source ∈ 𝓝 z₀ :=
    (hec.isOpen_inter_preimage hU (chartAt ℂ (e z₀)).open_source).mem_nhds
      ⟨hz₀, mem_chart_source ℂ (e z₀)⟩
  have hz₀D : z₀ ∈ pbDom e U z₀ :=
    mem_pbDom_iff.2 ⟨by simp [chartAt_complex], by simpa [chartAt_complex] using hz₀,
      by simpa [chartAt_complex] using mem_chart_source ℂ (e z₀)⟩
  have hcont : ContinuousAt (pbQD q e z₀) z₀ :=
    ((differentiableOn_pbQD hq hU hec hed z₀).differentiableAt
      ((isOpen_pbDom hU hec z₀).mem_nhds hz₀D)).continuousAt
  refine (hcont.congr ?_).continuousWithinAt
  filter_upwards [hN] with w hw
  exact (pbQD_self_eq hq hU hed hw.1 hw.2).symm

/-- The pullback of the metric `|q|^{1/2}`. -/
def qDensity (q : X → ℂ → ℂ) (e : ℂ → X) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt ‖pbQD q e z z‖)

/-- **The single-class upper test for `|q|^{1/2}`.** -/
theorem curveMod_mul_sq_le_quadDiffNorm {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {γ : C(Circle, X)} {L : ℝ≥0∞}
    (hlen : ∀ A : ConfAnnulus X, A.HasCore γ →
      ∀ᵐ r ∂(volume.restrict (Ioo A.r₁ A.r₂)),
        L ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, qDensity q A.e (Complex.polarCoord.symm (r, θ))) :
    curveMod γ * L ^ 2 ≤ quadDiffNorm q := by
  classical
  have hdo : ∀ A : ConfAnnulus X, IsOpen A.dom := fun A => isOpen_annulus _ _
  have hqc : ∀ A : ConfAnnulus X, ContinuousOn (qDensity q A.e) A.dom := fun A =>
    ENNReal.continuous_ofReal.comp_continuousOn
      ((Real.continuous_sqrt.comp continuous_norm).comp_continuousOn
        (continuousOn_pbQD_self hq (hdo A) A.holo))
  refine curveMod_mul_sq_le (fun A => A.dom.indicator (qDensity q A.e)) (fun A => ?_)
    (fun A hA => ?_) (fun A hA => ?_)
  · rw [← piecewise_eq_indicator]
    exact (hqc A).measurable_piecewise continuousOn_const (hdo A).measurableSet
  · filter_upwards [hlen A hA, ae_restrict_mem measurableSet_Ioo] with r h hr
    refine h.trans_eq ?_
    congr 1
    refine lintegral_congr fun θ => ?_
    rw [indicator_of_mem]
    show A.r₁ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < A.r₂
    rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero,
      abs_of_pos (A.pos.trans hr.1)]
    exact hr
  · calc ∫⁻ z in A.dom, A.dom.indicator (qDensity q A.e) z ^ 2
        = ∫⁻ z in A.dom, ENNReal.ofReal ‖pbQD q A.e z z‖ := by
          refine setLIntegral_congr_fun (hdo A).measurableSet fun z hz => ?_
          rw [indicator_of_mem hz, qDensity, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt (norm_nonneg _)]
      _ ≤ quadDiffNorm q := lintegral_pbQD_le_quadDiffNorm hq (hdo A) A.holo A.inj

end Thurston
