module

public import Thurston.Analysis.TransverseAdmissibility

@[expose] public section

/-! # The annular calibration furnished by a measured-foliation realisation -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The vertical differential at a marked structure has the prescribed
area and gives a lower bound on the transverse length of every
absolutely continuous annulus circle in each marked class. -/
structure AnnularFoliationRealisation (G : SimpleClass A → ℝ≥0∞) (m : MarkedStructure S) where
  q : puncturedOpens (m.markImage A) → ℂ → ℂ
  holomorphic : IsHolQuadDiff q
  norm_eq : quadDiffNorm q = normSq m G
  transverse (n : MarkedStructure S) (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (n.markImage A))) :
    D.HasCore ((n.puncturedMarking A : C(_, _)).comp β.loop) →
    ∀ s ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
      let e := ((n.puncturedMarking A).symm.trans (m.puncturedMarking A)) ∘ D.e
      LocallyACCircle e s → G (Quotient.mk _ β) ≤ transverseLogCircleLength q e s

/-- At the defining marking the calibration is already expressed
in the annulus chart itself. -/
theorem AnnularFoliationRealisation.transverse_self
    {G : SimpleClass A → ℝ≥0∞} {m : MarkedStructure S} (Q : AnnularFoliationRealisation G m)
    (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A)))
    (hD : D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop)) :
    ∀ s ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
      LocallyACCircle D.e s → G (Quotient.mk _ β) ≤ transverseLogCircleLength Q.q D.e s := by
  have hE : ((m.puncturedMarking A).symm.trans (m.puncturedMarking A)) ∘ D.e = D.e :=
    funext fun z => (m.puncturedMarking A).apply_symm_apply (D.e z)
  simpa only [hE] using Q.transverse m β D hD

end Thurston
