module

public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Cylinder.MaximalCylinder
public import Thurston.Cylinder.CylinderLift
public import Thurston.MS.LocalInverse
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section

/-! # The direction of a marked flat core in a round conformal chart -/

open Set Filter Metric Complex Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- A round circle mapped into a horizontal flat core has the
corresponding positive quadratic coefficient direction after
multiplication by the square of the round parameter. -/
theorem FlatCylChart.positive_direction_of_round_core
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v : ℂ} (D : FlatCylChart (v • q))
    {U : Set ℂ} (hU : IsOpen U) {e : ℂ → X}
    (he : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) (hei : InjOn e U)
    {ρ h : ℝ} (hρ : 0 < ρ) (hS : sphere (0 : ℂ) ρ ⊆ U)
    (hCore : ∀ z ∈ sphere (0 : ℂ) ρ, ∃ w ∈ flatStrip D.w, w.im = h ∧ D.F w = e z)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) ρ) :
    ∃ a : ℝ, 0 < a ∧ v * (z ^ 2 * pbQD q e z z) = a := by
  obtain ⟨w, hw, hwim, hwe⟩ := hCore z hz
  have hq' : IsHolQuadDiff (v • q) := (holQuadDiffSubmodule _).smul_mem v hq
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 (isOpen_flatStrip D.w) w hw
  obtain ⟨r, hr, hi⟩ := s26v_a_natAt_injOn ((holQuadDiffSubmodule _).neg_mem hq') hR
    (fun x hx => D.natural_neg_at (hRU hx))
  have hDnear : ∀ᶠ x in 𝓝 w, x ∈ flatStrip D.w := (isOpen_flatStrip D.w).mem_nhds hw
  obtain ⟨s, hs, hsD, hDs⟩ := MS.exists_holomorphic_localInverse
    (hDnear.mono fun _ hx => D.vert.mdifferentiableAt hx) ⟨ball w r, ball_mem_nhds _ hr, hi⟩
  let g := s ∘ e
  have hg : g z = w := by
    change s (e z) = w
    rw [← hwe]
    exact hsD.self_of_nhds
  have hec := (he z (hS hz)).continuousAt
  have hEq : D.F ∘ g =ᶠ[𝓝 z] e := by
    change ∀ᶠ x in 𝓝 z, D.F (s (e x)) = e x
    exact hec.eventually (show ∀ᶠ y in 𝓝 (e z), D.F (s y) = y by rwa [← hwe])
  have hgd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x := by
    have hS' : ∀ᶠ y in 𝓝 (e z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y := by rwa [← hwe]
    filter_upwards [hec.eventually hS', hU.mem_nhds (hS hz)] with x hx hxU
    exact (hx.comp x (he x hxU)).differentiableAt
  have hgDiff := hgd.self_of_nhds
  have hgU : ∀ᶠ x in 𝓝 z, g x ∈ flatStrip D.w :=
    hgDiff.continuousAt.eventually (hg.symm ▸ hDnear)
  have hgnz : deriv g z ≠ 0 := by
    obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.1
      (hgd.and (hEq.and (show ∀ᶠ x in 𝓝 z, x ∈ U from hU.mem_nhds (hS hz))))
    apply TauCeti.deriv_ne_zero_of_injOn
      (fun x hx => ((hBall x hx).1).differentiableWithinAt) isOpen_ball _ (mem_ball_self hδ)
    intro x hx y hy heq
    apply hei (hBall x hx).2.2 (hBall y hy).2.2
    exact ((hBall x hx).2.1).symm.trans ((congrArg D.F heq).trans (hBall y hy).2.1)
  have hzRange : z ∈ range (circleMap (0 : ℂ) ρ) := by
    rwa [range_circleMap, abs_of_pos hρ]
  obtain ⟨θ, hθ⟩ := hzRange
  have hLine (t : ℝ) (ht : g (circleMap 0 ρ t) ∈ flatStrip D.w)
      (heq : D.F (g (circleMap 0 ρ t)) = e (circleMap 0 ρ t)) :
      (g (circleMap 0 ρ t)).im = h := by
    obtain ⟨x, hx, hxim, hxe⟩ := hCore _ (circleMap_mem_sphere _ hρ.le _)
    obtain ⟨n, hn⟩ := D.inj _ ht x hx (heq.trans hxe.symm)
    have hIm := congrArg Complex.im hn
    simpa only [hxim, add_im, mul_im, Complex.intCast_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      using hIm.symm
  have hNear : ∀ᶠ t in 𝓝 θ, (g (circleMap 0 ρ t)).im = h := by
    have hc : Tendsto (circleMap (0 : ℂ) ρ) (𝓝 θ) (𝓝 z) := hθ ▸ (continuous_circleMap _ _).continuousAt
    filter_upwards [hc.eventually hgU, hc.eventually hEq] with t ht heq
    exact hLine t ht heq
  let C := (z * I) * deriv g z
  have hDeriv : HasDerivAt (fun t : ℝ => g (circleMap 0 ρ t)) C θ := by
    have h1 := hasDerivAt_circleMap (0 : ℂ) ρ θ
    have h2 : HasDerivAt g (deriv g z) (circleMap 0 ρ θ) := hθ.symm ▸ hgDiff.hasDerivAt
    change HasDerivAt (g ∘ circleMap 0 ρ) C θ
    simpa only [C, hθ, smul_eq_mul] using h2.scomp θ h1
  have hIm0 : C.im = 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hDeriv).unique
      ((hasDerivAt_const θ h).congr_of_eventuallyEq hNear)
  have hz0 : z ≠ 0 := by
    intro he
    have hn := mem_sphere_zero_iff_norm.1 hz
    exact hρ.ne' (by simpa [he] using hn.symm)
  have hC0 : C ≠ 0 := mul_ne_zero (mul_ne_zero hz0 Complex.I_ne_zero) hgnz
  have hCReal : C = (C.re : ℂ) := by apply Complex.ext <;> simp [hIm0]
  have hCr : C.re ≠ 0 := fun hz => hC0 (by simpa only [hz, Complex.ofReal_zero] using hCReal)
  have hCoef : liftQD (v • q) D.F (g z) (g z) = -1 := by
    have h := (D.vert (g z) (hg.symm ▸ hw)).2.2.self_of_nhds
    simpa [liftQD, chartAt_complex, Function.comp_apply] using h
  have hPB : pbQD (v • q) e z z = -(deriv g z) ^ 2 := by
    rw [← pbQD_diagonal_congr_of_eventuallyEq (q := v • q) hEq]
    have h := pbQD_diagonal_comp_eq_liftQD hq' hgDiff.mdifferentiableAt
      (D.vert.mdifferentiableAt (hg.symm ▸ hw)) (g z) (mem_chart_source ℂ (g z))
    simpa [chartAt_complex, hCoef, neg_one_mul] using h
  have hSmul : pbQD (v • q) e z z = v * pbQD q e z z := by
    simp [pbQD, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨C.re ^ 2, sq_pos_of_ne_zero hCr, ?_⟩
  rw [Complex.ofReal_pow, ← hCReal]
  calc v * (z ^ 2 * pbQD q e z z) = z ^ 2 * pbQD (v • q) e z z := by rw [hSmul]; ring
    _ = C ^ 2 := by
      rw [hPB]
      simp only [C, mul_pow, Complex.I_sq]
      ring

end Thurston

