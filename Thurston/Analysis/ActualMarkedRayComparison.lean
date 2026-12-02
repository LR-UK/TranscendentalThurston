module

public import Thurston.Foliation.AnnularCalibration
public import Thurston.Teichmuller.PuncturedMarkingQC
public import Thurston.Analysis.MarkedReferenceVariation
public import Thurston.Analysis.ActualIntrinsicAngularMass
public import Thurston.Analysis.RayEnergyCalibration

@[expose] public section

/-! # The two sharp estimates for the same actual calibrated pullback ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The actual depth markings have the sharp elapsed-time dilatation.
The calibrated differentials then obey the two-time reference
variation and the angular estimate with the same rescaled energies. -/
theorem actual_marked_ray_twoTime_and_angular_of_calibration
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ Ms Mt : ℕ → MarkedStructure S} {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hcs : IsPullbackChain f Ms k) (hct : IsPullbackChain f Mt k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    (ps : puncturedOpens ((Ms 0).markImage A)) (pt : puncturedOpens ((Mt 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ}
    {qs : puncturedOpens ((Ms 0).markImage A) → ℂ → ℂ}
    {qt : puncturedOpens ((Mt 0).markImage A) → ℂ → ℂ}
    {s t ks kt : ℝ} (hst : s < t)
    (hTs : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Ms 0).puncturedMarking A)) q qs ks)
    (hTt : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Mt 0).puncturedMarking A)) q qt kt)
    (hKs : (1 + ks) / (1 - ks) = Real.exp (2 * s))
    (hKt : (1 + kt) / (1 - kt) = Real.exp (2 * t))
    {G : SimpleClass A → ℝ≥0∞}
    (ηs : AnnularFoliationRealisation G (Ms k)) (ηt : AnnularFoliationRealisation G (Mt k))
    (hηs : quadDiffNorm ηs.q ≠ ⊤) (hηt : quadDiffNorm ηt.q ≠ ⊤)
    [SecondCountableTopology (puncturedOpens ((Ms k).markImage A))]
    [SecondCountableTopology (puncturedOpens ((Mt k).markImage A))]
    [Nonempty (puncturedOpens ((Ms k).markImage A))]
    [Nonempty (puncturedOpens ((Mt k).markImage A))]
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    [MeasurableSpace (puncturedOpens ((Ms k).markImage A))]
    [BorelSpace (puncturedOpens ((Ms k).markImage A))]
    [MeasurableSpace (puncturedOpens ((Mt k).markImage A))]
    [BorelSpace (puncturedOpens ((Mt k).markImage A))]
    {E : ℝ} (hE : Real.exp (2 * t) * (quadDiffNorm ηt.q).toReal ≤ E) :
    let Es := Real.exp (2 * s) * (quadDiffNorm ηs.q).toReal
    let Et := Real.exp (2 * t) * (quadDiffNorm ηt.q).toReal
    let δ := ENNReal.ofReal (Et - Es + 2 * Real.sqrt (2 * E * (Et - Es)))
    let νs := rayReferenceArea ((Ms k).puncturedMarking A) ηs.q s
    let νt := rayReferenceArea ((Mt k).puncturedMarking A) ηt.q t
    let V := puncturedRegularRayDomain f A Mt k pt qt
    let Q := (Real.exp (-(2 * t)) : ℂ) • qt
    let H := puncturedCompMap f Mt A k pt
    (∀ B, MeasurableSet B → νt B ≤ νs B + δ ∧ νs B ≤ νt B + δ) ∧
      Real.exp (2 * t) * ((quadDiffNorm ηt.q).toReal -
        ∫ z in V, liftedQuadraticPhase Q ηt.q H V z ∂quadAreaMeasure ηt.q) ≤
        2 / (1 - Real.exp (-(2 * (t - s)))) * (Et - Es) := by
  intro Es Et δ νs νt V Q H
  obtain ⟨K, hK, hP⟩ := (Ms k).exists_relative_punctured_quasiconformal (Mt k) A
  have hKrel := (actual_punctured_ray_local_geometry hf hsing hA hcount hc₀ hcs hct
    ⟨K, hK⟩ ⟨K, hP⟩ p₀ ps pt hst.le hTs hTt hKs hKt).1
  have hEarly := rescaled_normSq_le_transversePullback_area (Ms k) G hKrel ηt.holomorphic
    hηt (ηt.transverse (Ms k)) s
  rw [← ηs.norm_eq] at hEarly
  refine ⟨?_, ?_⟩
  · intro B hB
    exact rayReferenceArea_le_add_of_twoTimeCalibrations (Ms k) (Mt k) G hKrel
      ηs.holomorphic ηt.holomorphic hηs hηt ηs.norm_eq.symm
      ηs.transverse_self (ηt.transverse (Ms k)) hE hB
  · exact actual_intrinsic_angular_defect_le hf hsing hA hcount hc₀ hcs hct
      ⟨K, hK⟩ ⟨K, hP⟩ p₀ ps pt hst hTs hTt hKs hKt ηt.holomorphic hηt hEarly

end Thurston
