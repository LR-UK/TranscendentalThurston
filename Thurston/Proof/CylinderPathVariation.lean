module

public import Thurston.Proof.CylinderHeightExpression
public import Thurston.Levy.FlatVariationCoordinates

@[expose] public section

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff

namespace Thurston.FlatCylChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} (D : FlatCylChart q)

private theorem exists_height_expression_at_chart_point (hq : IsHolQuadDiff q)
    (a : X) {w : ℂ} (hw : w ∈ (chartAt ℂ a).target)
    (hD : (chartAt ℂ a).symm w ∈ D.annulus.image) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S w ∧
      (∀ᶠ u in 𝓝 w, D.height ((chartAt ℂ a).symm u) = (S u).im) ∧
      q a w = -((deriv S w) ^ 2) := by
  have hI : (chartAt ℂ a).symm w ∈ D.F '' flatStrip D.w := by rwa [← D.image_annulus]
  obtain ⟨z, hz, hZ⟩ := hI
  have hs : D.F z ∈ (chartAt ℂ a).source := hZ.symm ▸ (chartAt ℂ a).map_target hw
  have h := D.exists_local_height_expression hq a hz hs
  dsimp only at h
  rw [hZ, (chartAt ℂ a).right_inv hw] at h
  exact h

/-- The same local expression holds in any holomorphic coordinate
representing the differential. -/
theorem exists_local_height_expression_in_chart (hq : IsHolQuadDiff q)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qE : ℂ → ℂ)
    (hCov : ∀ a w, w ∈ e.target → e.symm w ∈ (chartAt ℂ a).source →
      qE w = q a (chartAt ℂ a (e.symm w)) * deriv (chartAt ℂ a ∘ e.symm) w ^ 2)
    {w : ℂ} (hw : w ∈ e.target) (hD : e.symm w ∈ D.annulus.image) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S w ∧
      (∀ᶠ u in 𝓝 w, D.height (e.symm u) = (S u).im) ∧
      qE w = -((deriv S w) ^ 2) := by
  let a := e.symm w
  let c := chartAt ℂ a
  let T := c ∘ e.symm
  let U := e.target ∩ e.symm ⁻¹' c.source
  have hU : IsOpen U := e.isOpen_inter_preimage_symm c.open_source
  have hwU : w ∈ U := ⟨hw, mem_chart_source ℂ a⟩
  have hT : AnalyticAt ℂ T w :=
    (show DifferentiableOn ℂ T U from fun z hz =>
      (mdifferentiableAt_iff_differentiableAt.1
        (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz.2).mdifferentiableAt
          (show (ω : ℕ∞ω) ≠ 0 by simp)).comp z
            ((contMDiffAt_symm_of_mem_maximalAtlas he hz.1).mdifferentiableAt (by simp)))).differentiableWithinAt).analyticAt
      (hU.mem_nhds hwU)
  have hTmem : T w ∈ c.target := c.map_source hwU.2
  have hRead : c.symm (T w) = e.symm w := c.left_inv hwU.2
  obtain ⟨S, hS, hHeight, hSsq⟩ := D.exists_height_expression_at_chart_point hq a hTmem (hRead.symm ▸ hD)
  refine ⟨S ∘ T, hS.comp hT, ?_, ?_⟩
  · have hN : ∀ᶠ z in 𝓝 w, z ∈ U := hU.mem_nhds hwU
    filter_upwards [hN, hT.continuousAt hHeight] with z hz hZ
    change D.height (c.symm (T z)) = (S (T z)).im at hZ
    have hL : c.symm (T z) = e.symm z := c.left_inv hz.2
    rwa [hL] at hZ
  · rw [hCov a w hw hwU.2, deriv_comp w hS.differentiableAt hT.differentiableAt]
    change q a (T w) * deriv T w ^ 2 = _
    rw [hSsq]
    ring

/-- The height is a smooth real coordinate along a smooth chart
path in the cylinder. -/
theorem contDiffOn_height_chart_path (hq : IsHolQuadDiff q)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qE : ℂ → ℂ)
    (hCov : ∀ a z, z ∈ e.target → e.symm z ∈ (chartAt ℂ a).source →
      qE z = q a (chartAt ℂ a (e.symm z)) * deriv (chartAt ℂ a ∘ e.symm) z ^ 2)
    (p : ℝ → ℂ) (J : Set ℝ) (hp : ContDiffOn ℝ 1 p J)
    (hT : MapsTo p J e.target)
    (hF : MapsTo (e.symm ∘ p) J D.annulus.image) :
    ContDiffOn ℝ 1 (fun x => D.height (e.symm (p x))) J := by
  intro x hx
  obtain ⟨S, hS, hEq, -⟩ := D.exists_local_height_expression_in_chart hq e he qE hCov (hT hx) (hF hx)
  have hSmooth : ContDiffAt ℝ 1 (fun u => (S u).im) (p x) :=
    (Complex.imCLM.contDiff.contDiffAt).comp (p x) hS.restrictScalars.contDiffAt
  have hPath := hSmooth.comp_contDiffWithinAt x (hp x hx)
  have H : (fun t => D.height (e.symm (p t))) =ᶠ[𝓝[J] x]
      (fun t => (S (p t)).im) :=
    hp.continuousOn x hx hEq
  exact hPath.congr_of_eventuallyEq H (H.eq_of_nhdsWithin hx)

/-- In a vertical cylinder the transverse speed is the absolute rate
of change of height. -/
theorem abs_deriv_height_eq_transverse_speed (hq : IsHolQuadDiff q)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qE : ℂ → ℂ)
    (hCov : ∀ a z, z ∈ e.target → e.symm z ∈ (chartAt ℂ a).source →
      qE z = q a (chartAt ℂ a (e.symm z)) * deriv (chartAt ℂ a ∘ e.symm) z ^ 2)
    {p : ℝ → ℂ} {x : ℝ} (hp : DifferentiableAt ℝ p x)
    (hT : p x ∈ e.target)
    (hF : e.symm (p x) ∈ D.annulus.image)
    {root : ℂ} (hRoot : root ^ 2 = qE (p x)) :
    |deriv (fun t => D.height (e.symm (p t))) x| =
      |(root * deriv p x).re| := by
  obtain ⟨S, hS, hEq, hSq⟩ := D.exists_local_height_expression_in_chart hq e he qE hCov hT hF
  have hPsi : (fun t => D.height (e.symm (p t))) =ᶠ[𝓝 x]
      (fun t => (S (p t)).im) := hp.continuousAt hEq
  have hS' := (hS.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    hp.hasDerivAt
  have hD : HasDerivAt (fun t => (S (p t)).im)
      (deriv S (p x) * deriv p x).im x := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hS'
    change HasDerivAt (fun t => (S (p t)).im) (deriv p x * deriv S (p x)).im x at h
    simpa only [mul_comm (deriv p x)] using h
  have hSq' : (root * deriv p x) ^ 2 =
      ((Complex.I * deriv S (p x)) * deriv p x) ^ 2 := by
    rw [mul_pow, hRoot, hSq, mul_pow, mul_pow, Complex.I_sq, neg_one_mul]
  rw [hPsi.deriv_eq, hD.deriv]
  have hAbs := (abs_components_eq_of_sq_eq hSq').1
  rw [mul_assoc, Complex.I_mul_re, abs_neg] at hAbs
  exact hAbs.symm

end Thurston.FlatCylChart

