module

public import Thurston.Analysis.AngularEnergy
public import Thurston.Analysis.TransportedQuadraticArea

@[expose] public section

/-! # The exterior and angular contributions on each compatible chart piece -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The angular loss on the regular part, and the whole mass on the exterior,
are bounded pointwise by the unused transported transverse-covector area. -/
theorem ae_angularMass_le_transverse_unused
    {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (x : X) (y : Y)
    {U V : Set ℂ} (hU : MeasurableSet U) (hUV : U ⊆ MS.pairDomain h x y)
    {u : ℝ} (hu : 0 < u) (Q : ℂ → ℂ)
    (hreg : ∀ᵐ z ∂(volume.restrict U), z ∈ V → ∃ c d : ℂ,
      fderiv ℝ (MS.pairExpr h x y) z = (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear u).comp (ContinuousLinearMap.mul ℝ ℂ c)) ∧ Q z * d ^ 2 = 1)
    (hext : ∀ᵐ z ∂(volume.restrict U), z ∉ V → dzbar (MS.pairExpr h x y) z = 0) :
    let g := MS.pairExpr h x y
    let a := fun z => (transportedQuadraticArea r h x y z).toReal
    let b := fun z => (transversePullbackDensity r h x z).toReal
    ∀ᵐ z ∂(volume.restrict U),
      ((1 - Real.exp (-(2 * u))) / 2) *
        (V.indicator (fun w => jacobian g w * (‖r y (g w)‖ - quadraticProjection (Q w) (r y (g w)))) z +
          Vᶜ.indicator a z) ≤
        a z - Real.exp (-(2 * u)) * b z ^ 2 := by
  classical
  intro g a b
  have hqc : IsKQC g (MS.pairDomain h x y) K := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 x y
  have hdiff := ae_mono (Measure.restrict_mono hUV le_rfl) (thm9_3_differentiable_ae hqc)
  filter_upwards [hdiff, ae_restrict_mem hU, hreg, hext] with z hdz hz h₁ h₂
  have hdom := hUV hz
  have hJ := ac_j_jacobian_nonneg hqc hdom hdz
  have ha : a z = jacobian g z * ‖r y (g z)‖ := by
    dsimp only [a, transportedQuadraticArea]
    rw [indicator_of_mem hdom, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  have hb : b z ^ 2 = pulledTransverseDensitySq (r y (g z)) (fderiv ℝ g z) := by
    dsimp only [b]
    rw [transversePullbackDensity_in_target_chart hr h.continuous x y hdom.1 hdom.2,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (pulledTransverseDensitySq_nonneg _ _)]
    rfl
  rw [hb]
  by_cases hzV : z ∈ V
  · obtain ⟨c, d, hcd, hunit⟩ := h₁ hzV
    rw [indicator_of_mem hzV, indicator_of_notMem (show z ∉ Vᶜ from fun h => h hzV), add_zero,
      ha, transverse_defect_of_chartStretch hdz hcd hunit]
    have hd : 0 ≤ ‖r y (g z)‖ - quadraticProjection (Q z) (r y (g z)) :=
      sub_nonneg.2 ((le_abs_self _).trans (abs_quadraticProjection_le_norm _ _))
    exact mul_le_mul_of_nonneg_right (by linarith [one_sub_exp_two_le_one_sub_exp_four hu.le])
      (mul_nonneg hJ hd)
  · rw [indicator_of_notMem hzV, indicator_of_mem (show z ∈ Vᶜ from hzV), zero_add, ha,
      transverse_defect_of_dzbar_eq_zero hdz (h₂ hzV)]
    have he := Real.exp_lt_one_iff.2 (show -(2 * u) < 0 by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hJ (norm_nonneg _))

end Thurston
