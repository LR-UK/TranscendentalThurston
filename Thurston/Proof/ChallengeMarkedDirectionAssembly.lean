module

public import Thurston.Proof.ChallengeAnnularCalibration
public import Thurston.Proof.ChallengeStretchedLength
public import Thurston.Levy.ClassicalMarkedSurfaceGeometry
public import Thurston.Analysis.QuadAreaScalar

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {O : MarkedSurface surfacePredicates S}

theorem quadDiffNorm_neg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) : quadDiffNorm (-q) = quadDiffNorm q := by
  simp [quadDiffNorm, surfaceIntegral, Pi.neg_apply]
/-- The quarter-turn of a finite-area differential represents
the horizontal foliation through the same Hubbard–Masur map. -/
def horizontalOfHubbardMasur
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O) (m : MarkedStructure S)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ) (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) :
    MeasuredFoliation surfacePredicates O (A : Set S) :=
  (G.hubbardMasur (publicMarkedStructure m)).choose
    (toPublicMarkedDifferential m (-q) ((holQuadDiffSubmodule _).neg_mem hq)
      ((quadDiffNorm_neg q).trans_ne hfin))

/-- The native direction package follows from the height scaling
along the ray and the checked annular and cylinder comparisons. -/
def nativeDirectionFoliations_of_ray_length
    (m₀ : MarkedStructure S)
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) (publicMarkedStructure m₀))
    (q : puncturedOpens (m₀.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    (hSim : HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m₀))
    (hRay : ∀ (m : MarkedStructure S) (t : ℝ≥0)
      (r : puncturedOpens (m.markImage A) → ℂ → ℂ),
      IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r (teichRayParameter t) →
      HasRegularRayLengthBound m (((Real.exp (-(2 * (t : ℝ))) : ℝ) : ℂ) • r) t
        (foliationCoordinates A ((G.hubbardMasur (publicMarkedStructure m₀)).choose
          (toPublicMarkedDifferential m₀ q hq hfin)).1)
        (foliationCoordinates A (horizontalOfHubbardMasur G m₀ q hq hfin).1)) :
    MarkedDirectionFoliations m₀ q (foliationCoordinates A
      ((G.hubbardMasur (publicMarkedStructure m₀)).choose (toPublicMarkedDifferential m₀ q hq hfin)).1) where
  horizontal := foliationCoordinates A (horizontalOfHubbardMasur G m₀ q hq hfin).1
  horizontal_finite := by
    rw [← foliationNormSq_eq_native]
    exact (horizontalOfHubbardMasur G m₀ q hq hfin).2.2
  vertical_calibration := annularFoliationRealisation_of_hubbardMasur G _
  vertical_cylinder := fun D α a ha hα =>
    nativeFoliationCoordinates_vertical_cylinder G m₀ q hq hfin hSim D α a ha hα
  flat_length := hRay

end TranscendentalThurston

#print axioms TranscendentalThurston.nativeDirectionFoliations_of_ray_length