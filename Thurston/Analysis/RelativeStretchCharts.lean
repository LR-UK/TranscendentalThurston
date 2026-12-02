module

public import Thurston.Analysis.AngularChartDefect
public import Thurston.MS.FinalQC

@[expose] public section

/-! # Natural coordinates for a relative change of ray marking -/

open Set Filter Function Topology Complex LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The real stretches add their time parameters. -/
theorem unstretch_add_time (s t : ℝ) (z : ℂ) :
    unstretch s (unstretch t z) = unstretch (s + t) z := by
  apply Complex.ext
  · simp only [unstretch_re, Real.exp_add, mul_assoc]
  · simp only [unstretch_im, neg_add, Real.exp_add, mul_assoc]

/-- Once natural coordinates at two times are lifted from the same reference
chart, the relative marking is the stretch by the difference of times. -/
theorem relMarking_comp_rayParam {B X Y : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℂ → B) (ψs : B ≃ₜ X) (ψt : B ≃ₜ Y) (s t : ℝ) :
    (ψs.symm.trans ψt) ∘ (ψs ∘ p ∘ unstretch (-s)) =
      (ψt ∘ p ∘ unstretch (-t)) ∘ unstretch (t - s) := by
  funext z
  change ψt (ψs.symm (ψs (p (unstretch (-s) z)))) =
    ψt (p (unstretch (-t) (unstretch (t - s) z)))
  rw [ψs.symm_apply_apply, unstretch_add_time,
    show -t + (t - s) = -s by ring]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- If the relative map is a stretch in corresponding natural parameters,
the derivative in the preferred charts has the exact factorisation used by
the sharp angular estimate. -/
theorem exists_fderiv_pairExpr_factor_of_local_stretch
    {h : X ≃ₜ Y} (x : X) (y : Y) {z : ℂ}
    {Fs : ℂ → X} {Ft : ℂ → Y} {u : ℝ}
    (hx : Fs 0 ∈ (chartAt ℂ x).source) (hy : Ft 0 ∈ (chartAt ℂ y).source)
    (hz : chartAt ℂ x (Fs 0) = z)
    (hmatch : h ∘ Fs =ᶠ[𝓝 0] Ft ∘ unstretch u)
    {cS cT : ℂ} (hcS : cS ≠ 0)
    (hS : HasDerivAt (fun w => chartAt ℂ x (Fs w)) cS 0)
    (hT : HasDerivAt (fun w => chartAt ℂ y (Ft w)) cT 0)
    (hFs : ContinuousAt Fs 0)
    (hhd : DifferentiableAt ℝ (MS.pairExpr h x y) z) :
    fderiv ℝ (MS.pairExpr h x y) z =
      (ContinuousLinearMap.mul ℝ ℂ cT).comp
        ((rayStretchLinear u).comp (ContinuousLinearMap.mul ℝ ℂ cS⁻¹)) := by
  let g := MS.pairExpr h x y
  let a := fun w => chartAt ℂ x (Fs w)
  let b := fun w => chartAt ℂ y (Ft w)
  have huv : unstretch u 0 = 0 := Complex.ext (by simp) (by simp)
  have he : g ∘ a =ᶠ[𝓝 0] b ∘ unstretch u := by
    filter_upwards [hmatch, hFs.eventually ((chartAt ℂ x).open_source.mem_nhds hx)] with w hw hsrc
    change chartAt ℂ y (h ((chartAt ℂ x).symm (chartAt ℂ x (Fs w)))) =
      chartAt ℂ y (Ft (unstretch u w))
    rw [(chartAt ℂ x).left_inv hsrc]
    exact congrArg (chartAt ℂ y) hw
  have hA : HasFDerivAt a (ContinuousLinearMap.mul ℝ ℂ cS) 0 :=
    (hS.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext w; simp [mul_comm])
  have hB : HasFDerivAt b (ContinuousLinearMap.mul ℝ ℂ cT) (unstretch u 0) := by
    rw [huv]
    exact (hT.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext w; simp [mul_comm])
  have hU : HasFDerivAt (unstretch u) (rayStretchLinear u) 0 := by
    rw [rayStretchLinear_eq_unstretchCLM]
    exact (unstretchCLM u).hasFDerivAt
  have hg := hhd.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g z) (a 0) := hz.symm ▸ hg
  have hL := (hg'.comp 0 hA).fderiv
  have hR := (hB.comp 0 hU).fderiv
  rw [he.fderiv_eq, hR] at hL
  ext w
  have hop := congrArg (fun D : ℂ →L[ℝ] ℂ => D (cS⁻¹ * w)) hL
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ← mul_assoc cS cS⁻¹ w, mul_inv_cancel₀ hcS, one_mul] using hop.symm

end Thurston
