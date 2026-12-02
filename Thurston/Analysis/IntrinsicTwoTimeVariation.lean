module

public import Thurston.Analysis.MarkedVariationMeasures
public import Thurston.Analysis.QuadAreaMeasure

@[expose] public section

/-! # The two-time area estimate as a comparison of intrinsic measures -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {A : Finset S}

/-- Compare the two actual quadratic area measures uniformly over arbitrary
measurable regions, using the annular calibrations of the same foliation. -/
theorem intrinsic_quadAreas_le_add_of_twoTimeCalibrations (m : MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞)
    {h : puncturedOpens (m.markImage A) ≃ₜ Y} {s t : ℝ}
    (hh : IsKQuasiconformal (Real.exp (2 * (t - s))) h)
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hrf : quadDiffNorm r ≠ ⊤) (hqf : quadDiffNorm q ≠ ⊤)
    (hrnorm : normSq m G = quadDiffNorm r)
    (hrcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle D.e u → G (Quotient.mk _ β) ≤ transverseLogCircleLength r D.e u)
    (hqcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle (h ∘ D.e) u → G (Quotient.mk _ β) ≤ transverseLogCircleLength q (h ∘ D.e) u)
    [SecondCountableTopology (puncturedOpens (m.markImage A))]
    [Nonempty (puncturedOpens (m.markImage A))]
    [MeasurableSpace (puncturedOpens (m.markImage A))]
    [BorelSpace (puncturedOpens (m.markImage A))]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : ℝ} (hE : Real.exp (2 * t) * (quadDiffNorm q).toReal ≤ E) :
    let Es := Real.exp (2 * s) * (quadDiffNorm r).toReal
    let Et := Real.exp (2 * t) * (quadDiffNorm q).toReal
    let δ := ENNReal.ofReal ((Et - Es) + 2 * Real.sqrt (2 * E * (Et - Es)))
    let νs := ENNReal.ofReal (Real.exp (2 * s)) • quadAreaMeasure r
    let νt := ENNReal.ofReal (Real.exp (2 * t)) • Measure.map h.symm (quadAreaMeasure q)
    ∀ W, MeasurableSet W → νt W ≤ νs W + δ ∧ νs W ≤ νt W + δ := by
  intro Es Et δ νs νt W hW
  obtain ⟨x, P, hP, hQ, hdom⟩ := exists_qc_chartPartitions hh
  have hvar := integral_abs_sub_le_markedTwoTimeVariation m G hh hr hq hrf hqf hrnorm
    hrcal hqcal hP hQ hdom hE
  have hs : quadAreaMeasure r = chartDensityMeasure (transversePullbackDensity r id) x P :=
    quadAreaMeasure_eq_chartDensityMeasure hr hP
  have ht : quadAreaMeasure q =
      chartDensityMeasure (transversePullbackDensity q id) (h ∘ x) (fun i => h '' P i) :=
    quadAreaMeasure_eq_chartDensityMeasure hq hQ
  have hcompare := rescaled_quadAreas_le_add_of_integral_abs_sub hr hrf hq hqf hh hP hQ hdom
    (Real.exp_nonneg (2 * s)) (Real.exp_nonneg (2 * t)) hvar W hW
  change (ENNReal.ofReal (Real.exp (2 * t)) • Measure.map h.symm (quadAreaMeasure q)) W ≤
      (ENNReal.ofReal (Real.exp (2 * s)) • quadAreaMeasure r) W + δ ∧
    (ENNReal.ofReal (Real.exp (2 * s)) • quadAreaMeasure r) W ≤
      (ENNReal.ofReal (Real.exp (2 * t)) • Measure.map h.symm (quadAreaMeasure q)) W + δ
  rw [hs, ht]
  exact hcompare

end Thurston
