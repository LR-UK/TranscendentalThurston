module

public import Thurston.Proof.ChallengeQuadraticArea

@[expose] public section

open Set Filter Function Topology TopologicalSpace Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  (V : Opens X) [Nonempty V]

/-- Extending to the ambient coordinates and restricting back gives
the original native differential. -/
theorem restrict_ambientDifferential {q : V → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    restrictDifferential V (ambientDifferential V q) = q := by
  funext a z
  by_cases hz : z ∈ (chartAt ℂ a).target
  · let e := differentialInverseChart V (a : X)
    let D := differentialChartDomain V (a : X)
    let c := chartAt ℂ a
    let z₀ := chartAt ℂ a a
    have hEq (w : ℂ) (hw : w ∈ c.target) : e w = c.symm w := by
      apply Subtype.ext
      exact (val_differentialInverseChart V (a : X) (chartTarget_subset_ambient V a hw)).trans
        ((s32w_opens_chart_facts V a).1 w hw).2.symm
    have hz₀ : z₀ ∈ c.target := mem_chart_target ℂ a
    have hCenter : e z₀ = a := (hEq z₀ hz₀).trans (c.left_inv (mem_chart_source ℂ a))
    have hLoc : pbLocal e z₀ =ᶠ[𝓝 z] id := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      change chartAt ℂ (e z₀) (e ((chartAt ℂ z₀).symm w)) = w
      rw [chartAt_complex z₀]
      change chartAt ℂ (e z₀) (e w) = w
      rw [hCenter, hEq w hw]
      exact c.right_inv hw
    have hIn : e z ∈ (chartAt ℂ (e z₀)).source := by
      rw [hCenter, hEq z hz]
      exact c.map_target hz
    have hDZ : z ∈ D := chartTarget_subset_ambient V a hz
    have hEqD := pbQD_self_eq hq (isOpen_differentialChartDomain V (a : X))
      (fun _ hw => mdifferentiableAt_differentialInverseChart V (a : X) hw) hDZ hIn
    change c.target.indicator (D.indicator (fun z => pbQD q e z z)) z = q a z
    rw [indicator_of_mem hz, indicator_of_mem hDZ, hEqD, pbQD]
    rw [hLoc.self_of_nhds, hLoc.deriv_eq, deriv_id]
    change q (e z₀) z * (1 : ℂ) ^ 2 = q a z
    rw [hCenter, one_pow, mul_one]
  · change (chartAt ℂ a).target.indicator _ z = q a z
    rw [indicator_of_notMem hz]
    exact (hq.1.1 a z hz).symm

/-- The public coefficients are determined by the holomorphic
differential they define on the open surface. -/
theorem ambient_restrictDifferential {q : X → ℂ → ℂ}
    (hq : IsHolomorphicDifferential 2 V.carrier q) :
    ambientDifferential V (restrictDifferential V q) = q := by
  funext a z
  let D := differentialChartDomain V a
  by_cases hz : z ∈ D
  · let e := differentialInverseChart V a
    let x := e z
    have hx : (x : X) = (chartAt ℂ a).symm z := val_differentialInverseChart V a hz
    have hxa : (x : X) ∈ (chartAt ℂ a).source := by
      rw [hx]
      exact (chartAt ℂ a).map_target hz.1
    have hZ : chartAt ℂ a (x : X) = z := by rw [hx, (chartAt ℂ a).right_inv hz.1]
    let τ := chartAt ℂ (x : X) ∘ (chartAt ℂ a).symm
    have ht : pbLocal e z =ᶠ[𝓝 z] τ := by
      filter_upwards [(isOpen_differentialChartDomain V a).mem_nhds hz] with w hw
      rw [pbLocal, chartAt_complex z]
      change chartAt ℂ x (e w) = chartAt ℂ (x : X) ((chartAt ℂ a).symm w)
      rw [(s32w_opens_chart_facts V x).2.1, val_differentialInverseChart V a hw]
    have hCenter : pbLocal e z z = chartAt ℂ x x := by
      rw [pbLocal, chartAt_complex z]
      rfl
    have hVal : restrictDifferential V q x (chartAt ℂ x x) =
        q (x : X) (chartAt ℂ (x : X) (x : X)) := by
      rw [restrictDifferential, indicator_of_mem (mem_chart_target ℂ x),
        (s32w_opens_chart_facts V x).2.1]
    change D.indicator _ z = q a z
    rw [indicator_of_mem hz]
    change pbQD (restrictDifferential V q) e z z = q a z
    have hTrans := hq.2 a (x : X) (x : X) x.2 hxa (mem_chart_source ℂ (x : X))
    rw [hZ] at hTrans
    rw [pbQD, hCenter, ht.deriv_eq, hVal]
    exact hTrans.symm
  · change D.indicator _ z = q a z
    rw [indicator_of_notMem hz]
    exact ((hq.1 a).2 hz).symm

variable [SecondCountableTopology X]

/-- The chart-partition value in the public definition equals native
quadratic area. -/
theorem quadDiffNorm_restrictDifferential {q : X → ℂ → ℂ} {a : ℝ≥0∞}
    (hq : IsHolomorphicDifferential 2 V.carrier q) (ha : HasQuadraticArea V.carrier q a) :
    quadDiffNorm (restrictDifferential V q) = a := by
  obtain ⟨n, p, E, hE, hDis, hCov, hArea⟩ := ha
  have hNative := ambientDifferential_area_sum (isHolQuadDiff_restrictDifferential V hq)
    p E hE hDis hCov
  rw [ambient_restrictDifferential V hq] at hNative
  exact hNative.trans hArea.symm

end TranscendentalThurston


