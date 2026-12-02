module

public import Thurston.Cylinder.MaximalCylinder
public import Thurston.Cylinder.CylinderLift
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Transitions between differently directed flat strips -/

open Set Filter Metric Topology Complex LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Two flat strips at a common point have a complex-affine transition.
Its linear part squares to the ratio of the two scalars multiplying
the underlying differential. -/
theorem FlatCylChart.exists_eventuallyEq_affine_transition
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v w : ℂ}
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    {z₀ z₁ : ℂ} (h₀ : z₀ ∈ flatStrip D.w) (h₁ : z₁ ∈ flatStrip E.w)
    (heq : D.F z₀ = E.F z₁) :
    ∃ c : ℂ, v * c ^ 2 = w ∧
      D.F =ᶠ[𝓝 z₀] fun z => E.F (z₁ + c * (z - z₀)) := by
  have hEqHol : IsHolQuadDiff (-(w • q)) :=
    (holQuadDiffSubmodule _).neg_mem ((holQuadDiffSubmodule _).smul_mem w hq)
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 (isOpen_flatStrip E.w) z₁ h₁
  obtain ⟨r, hr, hEinj⟩ := s26v_a_natAt_injOn hEqHol hR
    (fun z hz => E.natural_neg_at (hRsub hz))
  have hENear : ∀ᶠ z in 𝓝 z₁, z ∈ flatStrip E.w := (isOpen_flatStrip E.w).mem_nhds h₁
  obtain ⟨s, hs, hsE, hEs⟩ := MS.exists_holomorphic_localInverse
    (hENear.mono fun _ hz => E.vert.mdifferentiableAt hz)
    ⟨ball z₁ r, ball_mem_nhds _ hr, hEinj⟩
  let g := s ∘ D.F
  have hg₀ : g z₀ = z₁ := by
    change s (D.F z₀) = z₁
    rw [heq]
    exact hsE.self_of_nhds
  have hDc : ContinuousAt D.F z₀ := (D.vert z₀ h₀).1
  have hgEq : E.F ∘ g =ᶠ[𝓝 z₀] D.F := by
    change ∀ᶠ z in 𝓝 z₀, E.F (s (D.F z)) = D.F z
    exact hDc.eventually (show ∀ᶠ y in 𝓝 (D.F z₀), E.F (s y) = y by rw [heq]; exact hEs)
  have hgDiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z := by
    filter_upwards [hDc.eventually (heq.symm ▸ hs), (isOpen_flatStrip D.w).mem_nhds h₀] with z hz hDz
    exact (hz.comp z (D.vert.mdifferentiableAt hDz)).differentiableAt
  have hgCont := hgDiff.self_of_nhds.continuousAt
  have hgMem : ∀ᶠ z in 𝓝 z₀, g z ∈ flatStrip E.w :=
    hgCont.eventually (hg₀.symm ▸ (isOpen_flatStrip E.w).mem_nhds h₁)
  have hSq : ∀ᶠ z in 𝓝 z₀, v * deriv g z ^ 2 = w := by
    filter_upwards [(isOpen_flatStrip D.w).mem_nhds h₀, hgMem, hgEq.eventually_nhds,
      hgDiff] with z hDz hEz he hgD
    have hpt : E.F (g z) = D.F z := he.self_of_nhds
    obtain ⟨-, hda, hdl⟩ := D.vert z hDz
    obtain ⟨-, hea, hel⟩ := E.vert (g z) hEz
    rw [hpt] at hea hel
    let Q := q (D.F z) (chartAt ℂ (D.F z) (D.F z))
    let d := deriv (fun u => chartAt ℂ (D.F z) (D.F u)) z
    let e := deriv (fun u => chartAt ℂ (D.F z) (E.F u)) (g z)
    have hDlaw : (v * Q) * d ^ 2 = -1 := hdl.self_of_nhds
    have hElaw : (w * Q) * e ^ 2 = -1 := by
      have h := hel.self_of_nhds
      rw [hpt] at h
      exact h
    have hd : d = e * deriv g z := by
      have hchain := hea.differentiableAt.hasDerivAt.comp z hgD.hasDerivAt
      exact (hchain.congr_of_eventuallyEq (he.mono fun u hu =>
        (congrArg (chartAt ℂ (D.F z)) hu).symm)).deriv
    calc
      v * deriv g z ^ 2 = -(v * deriv g z ^ 2) * ((w * Q) * e ^ 2) := by rw [hElaw]; ring
      _ = -w * ((v * Q) * d ^ 2) := by rw [hd]; ring
      _ = w := by rw [hDlaw]; ring
  let c := deriv g z₀
  have hc : v * c ^ 2 = w := hSq.self_of_nhds
  have hNonzero : w ≠ 0 := by
    intro hw
    obtain ⟨-, -, h⟩ := E.vert z₁ h₁
    have h' := h.self_of_nhds
    simp [hw] at h'
  have hcv : v ≠ 0 := fun hv => hNonzero (by simpa only [hv, zero_mul] using hc.symm)
  have hc₀ : c ≠ 0 := fun hz => hNonzero (by simpa [hz] using hc.symm)
  have hgAnalytic := analyticAt_iff_eventually_differentiableAt.2 hgDiff
  have hDerivSum : ∀ᶠ z in 𝓝 z₀, deriv g z + c ≠ 0 := by
    have hCont : ContinuousAt (fun z => deriv g z + c) z₀ :=
      hgAnalytic.deriv.continuousAt.add continuousAt_const
    exact hCont.eventually_ne (show c + c ≠ 0 by rw [← two_mul]; exact mul_ne_zero two_ne_zero hc₀)
  have hDeriv : ∀ᶠ z in 𝓝 z₀, deriv g z = c := by
    filter_upwards [hSq, hDerivSum] with z hSz hSum
    have hSqEq := mul_left_cancel₀ hcv (hSz.trans hc.symm)
    have hMul : (deriv g z - c) * (deriv g z + c) = 0 := by linear_combination hSqEq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hMul).resolve_right hSum)
  let L (z : ℂ) := z₁ + c * (z - z₀)
  have hL (z : ℂ) : HasDerivAt L c z := by
    simpa [L] using (((hasDerivAt_id z).sub_const z₀).const_mul c).const_add z₁
  obtain ⟨ρ, hρ, hBall⟩ := Metric.eventually_nhds_iff_ball.1 (hgDiff.and hDeriv)
  have hEL : EqOn g L (ball z₀ ρ) := isOpen_ball.eqOn_of_deriv_eq
    (convex_ball _ _).isPreconnected
    (fun z hz => (hBall z hz).1.differentiableWithinAt)
    (fun z _ => (hL z).differentiableAt.differentiableWithinAt)
    (fun z hz => ((hBall z hz).2).trans (hL z).deriv.symm)
    (mem_ball_self hρ) (by simp [L, hg₀])
  refine ⟨c, hc, ?_⟩
  filter_upwards [hgEq, ball_mem_nhds z₀ hρ] with z hz hzB
  exact hz.symm.trans (congrArg E.F (hEL hzB))

end Thurston

