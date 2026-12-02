module

public import Thurston.Analysis.TransverseAdmissibility
public import Thurston.Analysis.TransverseAreaBound
public import Thurston.Analysis.QCChartPartition

@[expose] public section

/-! # The fixed-foliation norm supplies the lower ray energy bound -/

open Set LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {A : Finset S}

/-- The annular calibration of the common vertical foliation supplies the
earlier energy lower bound for the current pulled-back transverse density. -/
theorem rescaled_normSq_le_transversePullback_area (m : MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞)
    {h : puncturedOpens (m.markImage A) ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    [SecondCountableTopology (puncturedOpens (m.markImage A))]
    [Nonempty (puncturedOpens (m.markImage A))]
    (hcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle (h ∘ D.e) u →
        G (Quotient.mk _ β) ≤ transverseLogCircleLength q (h ∘ D.e) u) (s : ℝ) :
    Real.exp (2 * s) * (normSq m G).toReal ≤
      Real.exp (2 * s) * (densityArea (transversePullbackDensity q h)).toReal := by
  obtain ⟨x, P, hP, -, -⟩ := exists_qc_chartPartitions hh
  have hlower := normSq_le_densityArea_transversePullback m G hh hq hP hcal
  have hupper := densityArea_transversePullback_le hh hq
  have hB : densityArea (transversePullbackDensity q h) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hfin) hupper
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB hlower) (Real.exp_nonneg _)

end Thurston
