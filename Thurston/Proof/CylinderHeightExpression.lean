module

public import Thurston.Proof.CylinderHeightCoordinate
public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.MS.LocalInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston.FlatCylChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} (D : FlatCylChart q)

/-- In a cylinder, each chart sees the height as the imaginary part
of a local holomorphic strip coordinate. Its derivative squares to
the negative of the quadratic coefficient. -/
theorem exists_local_height_expression (hq : IsHolQuadDiff q)
    (a : X) {z : ℂ} (hz : z ∈ flatStrip D.w)
    (ha : D.F z ∈ (chartAt ℂ a).source) :
    let x := chartAt ℂ a (D.F z)
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S x ∧
      (∀ᶠ w in 𝓝 x, D.height ((chartAt ℂ a).symm w) = (S w).im) ∧
      q a x = -((deriv S x) ^ 2) := by
  dsimp only
  let c := chartAt ℂ a
  let T : ℂ → ℂ := c ∘ D.F
  let U := flatStrip D.w ∩ D.F ⁻¹' c.source
  have hO₀ : IsOpen (flatStrip D.w) :=
    Complex.continuous_im.isOpen_preimage _ isOpen_Ioo
  have hF : ContinuousOn D.F (flatStrip D.w) :=
    fun w hw => (D.vert w hw).1.continuousWithinAt
  have hO : IsOpen U := hF.isOpen_inter_preimage hO₀ c.open_source
  have hzU : z ∈ U := ⟨hz, ha⟩
  have hT (w : ℂ) (hw : w ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T w :=
    (mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas a) hw.2).comp _
      (D.vert.mdifferentiableAt hw.1)
  have hA : AnalyticAt ℂ T z :=
    (show DifferentiableOn ℂ T U from fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1 (hT w hw)).differentiableWithinAt).analyticAt
        (hO.mem_nhds hzU)
  have hPB : pbQD q D.F z z = -1 := by
    have hVert := (D.vert z hz).2.2.self_of_nhds
    simpa only [pbQD, pbLocal, chartAt_complex z, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Function.comp_id, Function.comp_def, id_eq] using hVert
  have hQuad : q a (T z) * deriv T z ^ 2 = -1 :=
    (pbQD_diagonal_in_chart hq (D.vert.mdifferentiableAt hz) a ha).symm.trans hPB
  have hNe : deriv T z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide), mul_zero] at hQuad
    norm_num at hQuad
  have hStrict := hA.hasStrictDerivAt
  have hFr := hStrict.hasStrictFDerivAt_equiv hNe
  let P := hFr.toOpenPartialHomeomorph T
  have hNearU : ∀ᶠ w in 𝓝 z, w ∈ U := hO.mem_nhds hzU
  obtain ⟨S, hS, hL, hR⟩ := MS.exists_holomorphic_localInverse (g := T)
    (hNearU.mono hT)
    ⟨P.source, P.open_source.mem_nhds hFr.mem_toOpenPartialHomeomorph_source, P.injOn⟩
  have hS₀ : S (T z) = z := hL.self_of_nhds
  have hAnalytic : AnalyticAt ℂ S (T z) := by
    obtain ⟨W, hW, hOpen, hWS⟩ := mem_nhds_iff.1 hS
    exact ((show DifferentiableOn ℂ S W from fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1 (hW hw)).differentiableWithinAt).analyticAt
        (hOpen.mem_nhds hWS))
  have hSnear : ∀ᶠ w in 𝓝 (T z), S w ∈ U := by
    have h0 : S (T z) ∈ U := hS₀.symm ▸ hzU
    exact hAnalytic.continuousAt.preimage_mem_nhds (hO.mem_nhds h0)
  have hHeight : ∀ᶠ w in 𝓝 (T z), D.height (c.symm w) = (S w).im := by
    filter_upwards [hSnear, hR] with w hw hr
    have hInv : D.F (S w) = c.symm w := by
      change c (D.F (S w)) = w at hr
      exact (c.left_inv hw.2).symm.trans (congrArg c.symm hr)
    rw [← hInv, D.height_eq_im_of_strip hw.1]
  have hDeriv : deriv T z * deriv S (T z) = 1 := by
    have hAt : DifferentiableAt ℂ T (S (T z)) := hS₀.symm ▸ hA.differentiableAt
    have hChain := deriv_comp (T z) hAt hAnalytic.differentiableAt
    rw [hS₀, (show T ∘ S =ᶠ[𝓝 (T z)] id from hR).deriv_eq, deriv_id] at hChain
    exact hChain.symm
  have hCoeff : q a (T z) = -(deriv S (T z)) ^ 2 := by
    calc
      q a (T z) = q a (T z) * (deriv T z * deriv S (T z)) ^ 2 := by rw [hDeriv]; simp
      _ = (q a (T z) * deriv T z ^ 2) * deriv S (T z) ^ 2 := by ring
      _ = _ := by rw [hQuad]; ring
  change ∃ S : ℂ → ℂ, AnalyticAt ℂ S (T z) ∧ _ ∧ q a (T z) = -(deriv S (T z) ^ 2)
  exact ⟨S, hAnalytic, hHeight, hCoeff⟩

end Thurston.FlatCylChart

