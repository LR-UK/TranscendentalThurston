module

public import Thurston.Proof.ChallengeCylinderVariation

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {O : MarkedSurface surfacePredicates S}

/-- Hubbard–Masur coordinates at a simple class are the infimum
of horizontal variations in that class. -/
theorem nativeFoliationCoordinates_height
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O)
    (m : MarkedStructure S)
    (q : IntegrableQuadraticDifferential (publicMarkedStructure m).surface
      ((publicMarkedStructure m).marking '' (A : Set S))) (β : SimpleClass A) :
    foliationCoordinates A ((G.hubbardMasur (publicMarkedStructure m)).choose q).1 β =
      ENNReal.ofReal (sInf {h : ℝ | ∃ v,
        HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S) q.1
          ((curveClassEquiv A).symm β) h v}) := by
  conv_lhs => rw [← (curveClassEquiv A).apply_symm_apply β, foliationCoordinates_apply]
  exact ((G.hubbardMasur (publicMarkedStructure m)).choose_spec q).2
    ((curveClassEquiv A).symm β)

/-- The finite-area Hubbard–Masur foliation satisfies the vertical
cylinder condition in the native theorem. -/
theorem nativeFoliationCoordinates_vertical_cylinder
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O)
    (m : MarkedStructure S)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ) (hq : IsHolQuadDiff q)
    (hFin : quadDiffNorm q ≠ ⊤)
    (hSim : HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m))
    (D : FlatCylChart q) (α : CurveRep A) (a : ℝ) (ha : a ∈ Ioo 0 D.w)
    (hα : ∀ t : ℝ, m.puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * t))) =
      D.F (((D.ℓ : ℂ) * (t : ℂ)) + (a : ℂ) * Complex.I)) (β : SimpleClass A) :
    ENNReal.ofReal D.w * Thurston.weightedCurve A 1 (Quotient.mk _ α) β ≤
      foliationCoordinates A ((G.hubbardMasur (publicMarkedStructure m)).choose
        (toPublicMarkedDifferential m q hq hFin)).1 β := by
  exact cylinder_width_mul_weighted_le_height m q hq hFin hSim _
    (fun c => nativeFoliationCoordinates_height G m _ (Quotient.mk _ c)) D α a ha hα β

end TranscendentalThurston

#print axioms TranscendentalThurston.nativeFoliationCoordinates_vertical_cylinder