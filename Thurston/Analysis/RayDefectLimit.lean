module

public import Thurston.Analysis.PushforwardCancellation

@[expose] public section

/-! # Vanishing exterior mass and angular defect along the bounded ray -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]

/-- The exterior area is bounded by the total area minus the signed
projection on the regular domain. In particular that defect is nonnegative. -/
theorem quadAreaMeasure_exterior_le_phase_defect
    {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤) {G : Y → X} {V : Set Y} (hV : MeasurableSet V)
    (hΦ : Measurable (liftedQuadraticPhase q r G V)) :
    ((quadAreaMeasure r) Vᶜ).toReal ≤
      (quadDiffNorm r).toReal - ∫ v in V, liftedQuadraticPhase q r G V v ∂quadAreaMeasure r := by
  let Φ := liftedQuadraticPhase q r G V
  let μ := quadAreaMeasure r
  letI : IsFiniteMeasure μ := ⟨by change quadAreaMeasure r univ < ⊤; rw [quadAreaMeasure_univ hr]; exact hrf.lt_top⟩
  have hΦi : Integrable Φ μ := integrable_liftedQuadraticPhase hr hrf hΦ
  have hb (v : Y) : Φ v ≤ 1 := by
    by_cases hv : v ∈ V
    · change liftedQuadraticPhase q r G V v ≤ 1
      rw [liftedQuadraticPhase, indicator_of_mem hv]
      exact (le_abs_self _).trans (abs_quadraticPhase_le_one _ _)
    · simp [Φ, liftedQuadraticPhase, hv]
  have hi : (∫ v in V, Φ v ∂μ) ≤ (μ V).toReal := by
    have h := integral_mono (μ := μ.restrict V) hΦi.integrableOn (integrable_const (1 : ℝ)) hb
    simpa only [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, smul_eq_mul, mul_one] using h
  change (μ Vᶜ).toReal ≤ (quadDiffNorm r).toReal - ∫ v in V, Φ v ∂μ
  have hc := measureReal_compl (μ := μ) hV
  change (μ Vᶜ).toReal = (μ univ).toReal - (μ V).toReal at hc
  rw [hc, show μ univ = quadDiffNorm r from quadAreaMeasure_univ hr]
  linarith

/-- A bound at a fixed positive time lag tends to zero when the energies
have a finite limit. The factor for lag one is the constant in the paper. -/
theorem tendsto_zero_of_lagged_rayEnergy_bound {E D : ℝ → ℝ} {L : ℝ}
    (hE : Tendsto E atTop (𝓝 L))
    (hD : ∀ᶠ t in atTop, 0 ≤ D t)
    (hbound : ∀ᶠ t in atTop,
      D t ≤ 2 / (1 - Real.exp (-2)) * (E t - E (t - 1))) :
    Tendsto D atTop (𝓝 0) := by
  have hlag : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun a => ⟨a + 1, fun t ht => ?_⟩
    linarith
  have hlate : Tendsto (fun t : ℝ => E (t - 1)) atTop (𝓝 L) := hE.comp hlag
  have hdiff : Tendsto (fun t : ℝ => E t - E (t - 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using hE.sub hlate
  have hmajor : Tendsto (fun t : ℝ => 2 / (1 - Real.exp (-2)) * (E t - E (t - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdiff.const_mul (2 / (1 - Real.exp (-2)))
  exact squeeze_zero' hD hbound hmajor

end Thurston
