module

public import Thurston.Analysis.MarkedRayAreaLimit
public import Thurston.Analysis.IntrinsicTwoTimeVariation

@[expose] public section

/-! # Expressing the two-time area estimate on the original marked surface -/

open Set MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold

noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The relative marking in the intrinsic comparison is the composition
of the two markings from the original punctured surface. Thus the same
error bounds the two rescaled measures on every fixed measurable region. -/
theorem rayReferenceArea_le_add_of_twoTimeCalibrations
    (m n : MarkedStructure S) (G : SimpleClass A → ℝ≥0∞) {s t : ℝ}
    (hh : IsKQuasiconformal (Real.exp (2 * (t - s)))
      ((m.puncturedMarking A).symm.trans (n.puncturedMarking A)))
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ}
    {q : puncturedOpens (n.markImage A) → ℂ → ℂ}
    (hr : IsHolQuadDiff r) (hq : IsHolQuadDiff q)
    (hrf : quadDiffNorm r ≠ ⊤) (hqf : quadDiffNorm q ≠ ⊤)
    (hrnorm : normSq m G = quadDiffNorm r)
    (hrcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle D.e u → G (Quotient.mk _ β) ≤ transverseLogCircleLength r D.e u)
    (hqcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        let e := ((m.puncturedMarking A).symm.trans (n.puncturedMarking A)) ∘ D.e
        LocallyACCircle e u → G (Quotient.mk _ β) ≤ transverseLogCircleLength q e u)
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    [SecondCountableTopology (puncturedOpens (m.markImage A))] [Nonempty (puncturedOpens (m.markImage A))]
    [MeasurableSpace (puncturedOpens (m.markImage A))] [BorelSpace (puncturedOpens (m.markImage A))]
    [SecondCountableTopology (puncturedOpens (n.markImage A))] [Nonempty (puncturedOpens (n.markImage A))]
    [MeasurableSpace (puncturedOpens (n.markImage A))] [BorelSpace (puncturedOpens (n.markImage A))]
    {E : ℝ} (hE : Real.exp (2 * t) * (quadDiffNorm q).toReal ≤ E)
    {B : Set (puncturedOpens A)} (hB : MeasurableSet B) :
    let Es := Real.exp (2 * s) * (quadDiffNorm r).toReal
    let Et := Real.exp (2 * t) * (quadDiffNorm q).toReal
    let δ := ENNReal.ofReal (Et - Es + 2 * Real.sqrt (2 * E * (Et - Es)))
    let νs := rayReferenceArea (m.puncturedMarking A) r s
    let νt := rayReferenceArea (n.puncturedMarking A) q t
    νt B ≤ νs B + δ ∧ νs B ≤ νt B + δ := by
  intro Es Et δ νs νt
  let a := m.puncturedMarking A
  let b := n.puncturedMarking A
  let h := a.symm.trans b
  let W := a '' B
  have hW : MeasurableSet W := a.measurableEmbedding.measurableSet_image.2 hB
  have hImage : h '' W = b '' B := by
    rw [show W = a '' B from rfl, image_image]
    congr 1
    funext x
    change b (a.symm (a x)) = b x
    rw [a.symm_apply_apply]
  obtain ⟨ht, hs⟩ :=
    intrinsic_quadAreas_le_add_of_twoTimeCalibrations m G hh hr hq hrf hqf hrnorm hrcal hqcal hE W hW
  have heqS : (ENNReal.ofReal (Real.exp (2 * s)) • quadAreaMeasure r) W = νs B := by
    rw [rayReferenceArea_apply a r s hB, smul_apply, smul_eq_mul]
  have heqT : (ENNReal.ofReal (Real.exp (2 * t)) • Measure.map h.symm (quadAreaMeasure q)) W =
      νt B := by
    change rayReferenceArea h q t W = rayReferenceArea b q t B
    rw [rayReferenceArea_apply h q t hW, hImage, rayReferenceArea_apply b q t hB]
  exact ⟨heqT ▸ heqS ▸ ht, heqS ▸ heqT ▸ hs⟩

end Thurston
