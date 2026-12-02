module

public import Thurston.Levy.PuncturedDifferentialExtension
public import Thurston.Cylinder.VIdentity
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

/-! # Divisor orders in conformal coordinates at the filled caps -/

open Set Filter Function Metric Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The preferred-coordinate divisor order at a filled puncture is
the order of the original differential in any conformal cap
coordinate. This holds for zeros and poles alike. -/
theorem meromorphic_order_of_extendedQD_in_cap_coordinate
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : TopologicalSpace.Opens X} (x₀ : U) {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {C : ℂ → X} {R : ℝ} (hR : 0 < R)
    (hC : ∀ z ∈ ball (0 : ℂ) R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C z)
    (hi : InjOn C (ball (0 : ℂ) R))
    (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), C z ∈ U)
    (hm : MeromorphicAt (extendPuncturedQD x₀ q (C 0)) (chartAt ℂ (C 0) (C 0))) :
    let F (z : ℂ) := pbQD q (openInclusionInverse U x₀ ∘ C) z z
    MeromorphicAt F 0 ∧
      meromorphicOrderAt F 0 = meromorphicOrderAt (extendPuncturedQD x₀ q (C 0)) (chartAt ℂ (C 0) (C 0)) := by
  let a := C 0
  let e := chartAt ℂ a
  let h : ℂ → ℂ := e ∘ C
  let Q := extendPuncturedQD x₀ q a
  let J := openInclusionInverse U x₀
  intro F
  have ha := mem_chart_source ℂ a
  have hZ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R ∧ C z ∈ e.source := by
    exact (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R from isOpen_ball.mem_nhds (mem_ball_self hR)).and
      ((hC 0 (mem_ball_self hR)).continuousAt.eventually (e.open_source.mem_nhds ha))
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ h z := by
    filter_upwards [hZ] with z hz
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hz.2).comp z (hC z hz.1))
  have hinj : ∃ S ∈ 𝓝 (0 : ℂ), InjOn h S := by
    refine ⟨ball 0 R ∩ C ⁻¹' e.source, hZ, ?_⟩
    intro z hz w hw he
    exact hi hz.1 hw.1 (e.injOn hz.2 hw.2 he)
  have hDer : deriv h 0 ≠ 0 := (hasStrictDerivAt_deriv_ne_zero_of_injOn hd hinj).2
  let V := ball (0 : ℂ) R ∩ C ⁻¹' e.source
  have hcont : ContinuousOn C (ball (0 : ℂ) R) := fun z hz =>
    (hC z hz).continuousAt.continuousWithinAt
  have hVo : IsOpen V := hcont.isOpen_inter_preimage isOpen_ball e.open_source
  have hVa : 0 ∈ V := ⟨mem_ball_self hR, ha⟩
  have hH : DifferentiableOn ℂ h V := fun z hz =>
    (mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hz.2).comp z (hC z hz.1))).differentiableWithinAt
  have han : AnalyticAt ℂ h 0 := hH.analyticAt (hVo.mem_nhds hVa)
  have hEq : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => deriv h z ^ 2) * (Q ∘ h) := by
    filter_upwards [hZ.filter_mono nhdsWithin_le_nhds, hreg] with z hz hzu
    have hdJ := openInclusionInverse_holomorphic x₀ hzu
    have hpb := pbQD_diagonal_comp_eq_liftQD hq (hC z hz.1) hdJ a hz.2
    have hz' : h z ∈ e.target := e.map_source hz.2
    have hzu' : e.symm (h z) ∈ U := by
      change e.symm (e (C z)) ∈ U
      rwa [e.left_inv hz.2]
    have hqEq : Q (h z) = liftQD q J a (h z) := by
      simp [Q, J, extendPuncturedQD, e, hz', hzu']
    change F z = deriv h z ^ 2 * Q (h z)
    exact hpb.trans (by rw [hqEq, mul_comm]; rfl)
  have hA : AnalyticAt ℂ (fun z => deriv h z ^ 2) 0 := han.deriv.pow 2
  have hM : MeromorphicAt Q (h 0) := hm
  have hcomp : MeromorphicAt (Q ∘ h) 0 := hM.comp_analyticAt (𝕜 := ℂ) (g := h) han
  refine ⟨(hA.meromorphicAt.mul hcomp).congr hEq.symm, ?_⟩
  rw [meromorphicOrderAt_congr hEq, meromorphicOrderAt_mul_of_ne_zero hA (pow_ne_zero 2 hDer),
    meromorphicOrderAt_comp_of_deriv_ne_zero han hDer]
  rfl

end Thurston
