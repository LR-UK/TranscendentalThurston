module

public import Thurston.Analysis.MarkedRayAreaLimit
public import Thurston.Analysis.RayDefectLimit

@[expose] public section

/-! # Vanishing exterior mass in the fixed ray marking -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- The fixed-lag angular comparison forces the exterior reference
mass to vanish. The same estimate gives vanishing signed angular loss. -/
theorem tendsto_rayReferenceArea_exterior_of_angular_bound
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {X : ℝ → Type*} [∀ t, TopologicalSpace (X t)] [∀ t, ChartedSpace ℂ (X t)]
    [∀ t, IsManifold 𝓘(ℂ) ω (X t)] [∀ t, SecondCountableTopology (X t)] [∀ t, Nonempty (X t)]
    {Z : ℝ → Type*} [∀ t, TopologicalSpace (Z t)] [∀ t, ChartedSpace ℂ (Z t)]
    [∀ t, IsManifold 𝓘(ℂ) ω (Z t)] [∀ t, SecondCountableTopology (Z t)] [∀ t, Nonempty (Z t)]
    [∀ t, MeasurableSpace (Z t)] [∀ t, BorelSpace (Z t)]
    (ψ : ∀ t, Y ≃ₜ Z t) (η : ∀ t, Z t → ℂ → ℂ)
    (hη : ∀ t, IsHolQuadDiff (η t)) (hfin : ∀ t, quadDiffNorm (η t) ≠ ⊤)
    (Q : ∀ t, X t → ℂ → ℂ) (G : ∀ t, Z t → X t)
    {V : Set Y} (hV : MeasurableSet V)
    (hPhi : ∀ t, Measurable (liftedQuadraticPhase (Q t) (η t) (G t) (ψ t '' V)))
    {E : ℝ} :
    let e (t : ℝ) := Real.exp (2 * t) * (quadDiffNorm (η t)).toReal
    let D (t : ℝ) := Real.exp (2 * t) * ((quadDiffNorm (η t)).toReal -
      ∫ z in ψ t '' V, liftedQuadraticPhase (Q t) (η t) (G t) (ψ t '' V) z ∂quadAreaMeasure (η t))
    Tendsto e atTop (𝓝 E) →
    (∀ᶠ t in atTop, D t ≤ 2 / (1 - Real.exp (-2)) * (e t - e (t - 1))) →
    Tendsto D atTop (𝓝 0) ∧
      Tendsto (fun t => rayReferenceArea (ψ t) (η t) t Vᶜ) atTop (𝓝 0) := by
  intro e D he hD
  have hVm (t : ℝ) : MeasurableSet (ψ t '' V) :=
    (ψ t).measurableEmbedding.measurableSet_image.2 hV
  have hEst (t : ℝ) : Real.exp (2 * t) * ((quadAreaMeasure (η t)) (ψ t '' V)ᶜ).toReal ≤ D t :=
    mul_le_mul_of_nonneg_left
      (quadAreaMeasure_exterior_le_phase_defect (hη t) (hfin t) (hVm t) (hPhi t)) (Real.exp_nonneg _)
  have hNonneg (t : ℝ) : 0 ≤ D t :=
    (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg).trans (hEst t)
  have hDzero : Tendsto D atTop (𝓝 0) :=
    tendsto_zero_of_lagged_rayEnergy_bound he (Eventually.of_forall hNonneg) hD
  have hReal (t : ℝ) : rayReferenceArea (ψ t) (η t) t Vᶜ =
      ENNReal.ofReal (Real.exp (2 * t) * ((quadAreaMeasure (η t)) (ψ t '' V)ᶜ).toReal) := by
    have hEv : quadAreaMeasure (η t) ((ψ t) '' V)ᶜ ≠ ⊤ := by
      apply ne_top_of_le_ne_top (hfin t)
      rw [← quadAreaMeasure_univ (hη t)]
      exact measure_mono (subset_univ _)
    rw [rayReferenceArea_apply _ _ _ hV.compl, (ψ t).image_compl,
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal hEv]
  have hMajor : Tendsto (fun t => ENNReal.ofReal (D t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hDzero
  exact ⟨hDzero, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
    (fun _ => bot_le) (fun t => (hReal t).trans_le (ENNReal.ofReal_le_ofReal (hEst t)))⟩

end Thurston
