module

public import Thurston.Analysis.ChartAngularMass
public import Thurston.Analysis.ReferenceTransverseDensity

@[expose] public section

/-! # The integrated angular and exterior estimate on a matched chart partition -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A measurable statement holds almost everywhere on the disjoint chart
measure whenever it holds on the planar piece of every chart. -/
theorem ae_chartPartitionMeasure_of_ae_pieces
    (x : ℕ → X) (P : ℕ → Set X) {p : ℕ × ℂ → Prop}
    (hm : MeasurableSet {z | p z})
    (h : ∀ i, ∀ᵐ z ∂volume.restrict (chartAt ℂ (x i) '' P i), p (i, z)) :
    ∀ᵐ z ∂chartPartitionMeasure x P, p z := by
  rw [chartPartitionMeasure, Measure.ae_sum_iff]
  intro i
  have hmk : Measurable (Prod.mk i : ℂ → ℕ × ℂ) := measurable_const.prodMk measurable_id
  exact (ae_map_iff hmk.aemeasurable hm).2 (h i)

/-- The integrated sum of exterior mass and signed angular defect is bounded
by the difference of the rescaled energies. The local geometric inputs
assert the regular stretch and exterior conformality in the paired charts. -/
theorem integral_matched_angularMass_le
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {h : X ≃ₜ Y} {s t : ℝ} (hst : s < t)
    (hh : IsKQuasiconformal (Real.exp (2 * (t - s))) h)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)))
    (V : ℕ → Set ℂ) (Q : ℕ → ℂ → ℂ)
    (hreg : ∀ i, ∀ᵐ z ∂volume.restrict (chartAt ℂ (x i) '' P i), z ∈ V i → ∃ c d : ℂ,
      fderiv ℝ (MS.pairExpr h (x i) (h (x i))) z = (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear (t - s)).comp (ContinuousLinearMap.mul ℝ ℂ c)) ∧ Q i z * d ^ 2 = 1)
    (hext : ∀ i, ∀ᵐ z ∂volume.restrict (chartAt ℂ (x i) '' P i), z ∉ V i →
      dzbar (MS.pairExpr h (x i) (h (x i))) z = 0)
    (D : ℕ × ℂ → ℝ) (hDm : Measurable D)
    (hDeq : ∀ i, ∀ᵐ z ∂volume.restrict (chartAt ℂ (x i) '' P i),
      let g := MS.pairExpr h (x i) (h (x i))
      D (i, z) = (V i).indicator (fun w => jacobian g w *
        (‖r (h (x i)) (g w)‖ - quadraticProjection (Q i w) (r (h (x i)) (g w)))) z +
        (V i)ᶜ.indicator (fun w => (transportedQuadraticArea r h (x i) (h (x i)) w).toReal) z)
    {Es : ℝ}
    (hEs : Es ≤ Real.exp (2 * s) * ∫ p,
      (transversePullbackDensity r h (x p.1) p.2).toReal ^ 2 ∂chartPartitionMeasure x P) :
    ∫ p, Real.exp (2 * t) * D p ∂chartPartitionMeasure x P ≤
      2 / (1 - Real.exp (-(2 * (t - s)))) * (Real.exp (2 * t) * (quadDiffNorm r).toReal - Es) := by
  let μ := chartPartitionMeasure x P
  let A (p : ℕ × ℂ) := (transportedQuadraticArea r h (x p.1) (h (x p.1)) p.2).toReal
  let b (p : ℕ × ℂ) := (transversePullbackDensity r h (x p.1) p.2).toReal
  let u := t - s
  let κ := (1 - Real.exp (-(2 * u))) / 2
  have hu : 0 < u := sub_pos.2 hst
  obtain ⟨hAm, hAi, hAmass, _⟩ := transportedQuadraticArea_chartPartition hr hrf hh hP hQ hdom
  have hb := isDensityFamily_transversePullbackDensity hr h.continuous
  have hbm : Measurable b := ENNReal.measurable_toReal.comp
    (measurable_from_prod_countable_right fun i => hb.1 (x i))
  have hbf : densityArea (transversePullbackDensity r h) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hrf)
      (densityArea_transversePullback_le hh hr)
  have hbi : Integrable (fun p => b p ^ 2) μ :=
    (integral_sq_chartPartitionMeasure_eq_densityArea hb (transversePullbackDensity_ne_top r h) hbf hP).1
  have hd : ∀ᵐ p ∂μ, κ * D p ≤ A p - Real.exp (-(2 * u)) * b p ^ 2 := by
    apply ae_chartPartitionMeasure_of_ae_pieces x P
    · exact measurableSet_le (measurable_const.mul hDm)
        (hAm.sub (measurable_const.mul (hbm.pow_const 2)))
    · intro i
      have h := ae_angularMass_le_transverse_unused hh hr (x i) (h (x i)) (hP.1 i).2 (hdom i)
        hu (Q i) (hreg i) (hext i)
      filter_upwards [h, hDeq i] with z hz he
      change κ * D (i, z) ≤ A (i, z) - Real.exp (-(2 * u)) * b (i, z) ^ 2
      rw [he]
      exact hz
  have hbound : ∀ᵐ p ∂μ, |D p| ≤ 2 * A p := by
    apply ae_chartPartitionMeasure_of_ae_pieces x P
    · exact measurableSet_le hDm.abs (measurable_const.mul hAm)
    · intro i
      let g := MS.pairExpr h (x i) (h (x i))
      have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 (x i) (h (x i))
      have hj := ae_mono (Measure.restrict_mono (hdom i) le_rfl) (thm9_6_cor2_jacobian_pos hqc)
      filter_upwards [hj, ae_restrict_mem (hP.1 i).2, hDeq i] with z hz hzi he
      have ha : A (i, z) = jacobian g z * ‖r (h (x i)) (g z)‖ := by
        dsimp only [A]
        rw [transportedQuadraticArea, indicator_of_mem (hdom i hzi), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal (norm_nonneg _)]
      rw [he]
      by_cases hV : z ∈ V i
      · rw [indicator_of_mem hV, indicator_of_notMem (show z ∉ (V i)ᶜ from fun h => h hV), add_zero, ha]
        have hp := abs_quadraticProjection_le_norm (Q i z) (r (h (x i)) (g z))
        have h₀ : 0 ≤ ‖r (h (x i)) (g z)‖ - quadraticProjection (Q i z) (r (h (x i)) (g z)) :=
          sub_nonneg.2 ((le_abs_self _).trans hp)
        rw [abs_of_nonneg (mul_nonneg hz.le h₀), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [neg_le_of_abs_le hp]) hz.le
      · rw [indicator_of_notMem hV, indicator_of_mem (show z ∈ (V i)ᶜ from hV), zero_add]
        change |A (i, z)| ≤ 2 * A (i, z)
        have ha₀ : 0 ≤ A (i, z) := ENNReal.toReal_nonneg
        rw [abs_of_nonneg ha₀]
        linarith
  have hDi : Integrable D μ := (hAi.const_mul 2).mono' hDm.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hbound)
  have hcoeff : Real.exp (2 * t) * Real.exp (-(2 * u)) = Real.exp (2 * s) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  have hscaled : ∀ᵐ p ∂μ, κ * (Real.exp (2 * t) * D p) ≤ Real.exp (2 * t) * A p - Real.exp (2 * s) * b p ^ 2 := by
    filter_upwards [hd] with p hp
    rw [← hcoeff, ← mul_assoc κ, mul_comm κ (Real.exp (2 * t)), mul_assoc, mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
  exact integral_angular_mass_le_of_unused_area (hAi.const_mul _) hbi (hDi.const_mul _) hu
    (by rw [integral_const_mul, hAmass]) hEs hscaled

end Thurston
