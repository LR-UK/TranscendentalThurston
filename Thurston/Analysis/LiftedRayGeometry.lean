module

public import Thurston.Analysis.LiftedNaturalParameter
public import Thurston.Analysis.RelativeStretchCharts
public import Thurston.Cylinder.RayAssembly

@[expose] public section

/-! # Matched natural parameters for the regular marked pullback ray -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A regular point has a natural parameter inverse centred at zero, in the
unrotated convention of the quadratic differential. -/
theorem exists_unrotated_ray_parameter {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {p : X} (hp : IsRegularPoint q p) :
    ∃ F : ℂ → X, F 0 = p ∧ ContinuousAt F 0 ∧
      AnalyticAt ℂ (fun z => chartAt ℂ p (F z)) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        q p (chartAt ℂ p (F z)) * deriv (fun w => chartAt ℂ p (F w)) z ^ 2 = 1 := by
  haveI : Nonempty X := ⟨p⟩
  obtain ⟨B, Z, R, hpB, -, hR, hB, hImg⟩ := exists_ball_flowBox hq hp (univ_mem : univ ∈ 𝓝 p)
  let F := fun z : ℂ => Function.invFunOn Z B (Z p + z)
  have hmem (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : Z p + z ∈ Z '' B := by
    rw [hImg, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rwa [Metric.mem_ball, dist_zero_right] at hz
  have hF0 : F 0 = p := by
    dsimp only [F]
    rw [add_zero]
    exact hB.2.2.1 (Function.invFunOn_mem ⟨p, hpB, rfl⟩) hpB (Function.invFunOn_eq ⟨p, hpB, rfl⟩)
  have hnat (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :=
    s26v_a_natAt_flowBox_inv hq hB (hmem z hz)
  have hFmd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z :=
    (natAt_mdifferentiable_unit hq (hnat z hz)).1.comp z
      ((hasDerivAt_id z).const_add (Z p)).differentiableAt.mdifferentiableAt
  have h₀ := Metric.ball_mem_nhds (0 : ℂ) hR
  have hz₀ := Metric.mem_ball_self hR (x := (0 : ℂ))
  have hFc := (hFmd 0 hz₀).continuousAt
  have hFs : ∀ᶠ z in 𝓝 (0 : ℂ), F z ∈ (chartAt ℂ p).source := by
    have hs : F 0 ∈ (chartAt ℂ p).source := hF0.symm ▸ mem_chart_source ℂ p
    exact hFc.eventually ((chartAt ℂ p).open_source.mem_nhds hs)
  refine ⟨F, hF0, hFc, Complex.analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
  · filter_upwards [h₀, hFs] with z hz hs
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hs).comp z (hFmd z hz))
  · filter_upwards [h₀, hFs] with z hz hs
    obtain ⟨d, hd, hqd⟩ := s26v_a_natAt_chart hq (hnat z hz) p hs
    have hder : HasDerivAt (fun w => chartAt ℂ p (F w)) d z := by
      change HasDerivAt ((fun u => chartAt ℂ p (Function.invFunOn Z B u)) ∘ (fun w => Z p + w)) d z
      simpa only [mul_one] using hd.comp z ((hasDerivAt_id z).const_add (Z p))
    rw [hder.deriv]
    exact hqd

variable {X' Y Y' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] [IsManifold 𝓘(ℂ) ω X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [IsManifold 𝓘(ℂ) ω Y']

/-- In the regular domain the continuing reference parametrisation gives the
normalised lifted natural parameter at the selected ray time. This holds in
any source chart containing the marked point. -/
theorem exists_lifted_normalised_ray_parameter
    {φ : X ≃ₜ X'} {ψ : Y ≃ₜ Y'} {q : X → ℂ → ℂ} {q' : X' → ℂ → ℂ} {k t : ℝ}
    (hφ : IsTeichmullerMap φ q q' k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {F : ℂ → X} (hF : ContinuousAt F 0)
    (hFa : AnalyticAt ℂ (fun z => chartAt ℂ (F 0) (F z)) 0)
    (hFn : ∀ᶠ z in 𝓝 (0 : ℂ),
      q (F 0) (chartAt ℂ (F 0) (F z)) * deriv (fun w => chartAt ℂ (F 0) (F w)) z ^ 2 = 1)
    {E : ℂ → Y} (hE : ContinuousAt E 0) {G : Y' → X'}
    (hG : ∀ᶠ y in 𝓝 (ψ (E 0)), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hGi : ∃ N ∈ 𝓝 (ψ (E 0)), InjOn G N)
    (hcomm : G ∘ ψ ∘ E =ᶠ[𝓝 0] φ ∘ F)
    (a : Y') (ha : ψ (E 0) ∈ (chartAt ℂ a).source) :
    let Ft := ψ ∘ E ∘ unstretch (-t)
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun z => chartAt ℂ a (Ft z)) d 0 ∧
      liftQD ((Real.exp (-(2 * t)) : ℂ) • q') G a (chartAt ℂ a (ψ (E 0))) * d ^ 2 = 1 := by
  intro Ft
  let Bt := φ ∘ F ∘ unstretch (-t)
  let p := φ (F 0)
  have h₀ : unstretch (-t) 0 = 0 := Complex.ext (by simp) (by simp)
  have hFt₀ : Ft 0 = ψ (E 0) := by simp only [Ft, Function.comp_apply, h₀]
  have hBt₀ : Bt 0 = p := by simp only [Bt, p, Function.comp_apply, h₀]
  obtain ⟨c, hc, hcq⟩ := exists_normalised_ray_parameter_deriv hφ hK hF hFa hFn
  change HasDerivAt (fun w => chartAt ℂ p (Bt w)) c 0 at hc
  change q' p (chartAt ℂ p p) * c ^ 2 = (Real.exp (2 * t) : ℂ) at hcq
  have hFt : ContinuousAt Ft 0 := ψ.continuous.continuousAt.comp_of_eq
    (hE.comp_of_eq (continuous_unstretch (-t)).continuousAt h₀) rfl
  have hBt : ContinuousAt Bt 0 := φ.continuous.continuousAt.comp_of_eq
    (hF.comp_of_eq (continuous_unstretch (-t)).continuousAt h₀) rfl
  have hBd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Bt 0 := by
    rw [mdifferentiableAt_iff_target]
    refine ⟨hBt, ?_⟩
    have hchart : extChartAt 𝓘(ℂ) (Bt 0) ∘ Bt = fun w => chartAt ℂ p (Bt w) := by
      funext w
      simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq, hBt₀]
    rw [hchart]
    exact hc.differentiableAt.mdifferentiableAt
  have hFcomp : G ∘ Ft =ᶠ[𝓝 0] Bt :=
    hcomm.comp_tendsto (by simpa only [ContinuousAt, h₀] using (continuous_unstretch (-t)).continuousAt (x := (0 : ℂ)))
  let qn := (Real.exp (-(2 * t)) : ℂ) • q'
  have hq : qn (Bt 0) (chartAt ℂ (Bt 0) (Bt 0)) * c ^ 2 = 1 := by
    rw [hBt₀]
    change (Real.exp (-(2 * t)) : ℂ) * q' p (chartAt ℂ p p) * c ^ 2 = 1
    rw [mul_assoc, hcq, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hc' : HasDerivAt (fun w => chartAt ℂ (Bt 0) (Bt w)) c 0 := by rwa [hBt₀]
  obtain ⟨d, hd, hdq⟩ := exists_lifted_naturalParameter_deriv hFt hBd
    (hFt₀.symm ▸ hG) (hFt₀.symm ▸ hGi) hFcomp qn hc' hq a (hFt₀.symm ▸ ha)
  refine ⟨d, ?_, hd, ?_⟩
  · intro he
    simpa [he] using hdq
  · simpa only [hFt₀] using hdq

end Thurston
