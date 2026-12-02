module

public import Thurston.Proof.ChallengeMarkedDirectionAssembly
public import Thurston.Proof.ChallengeClassicalBridge
public import Thurston.Proof.ChallengeReducedMeasuredGeometry
public import Thurston.Proof.ChallengeDeriveIntersectionUpperBound
public import Thurston.Obstruction.MarkedThurstonWithClassicalInputs

@[expose] public section

open Set Function Filter Topology Thurston Thurston.TeichM LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ}

local notation "P" => surfacePredicates
local notation "O" => publicMarkedStructure (MarkedStructure.base S)

/-- The remaining analytic comparison needed by the marked assembly is
the regular ray length bound for a single normalized differential. -/
def HasMarkedRayHeightLengthComparison (A : Finset S) : Prop :=
  ∀ (G : MeasuredFoliationGeometry P (A : Set S) O)
    (q : puncturedOpens ((MarkedStructure.base S).markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤),
    (∀ m : MarkedStructure S, HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m)) →
    ∀ (m : MarkedStructure S) (t : ℝ≥0) (r : puncturedOpens (m.markImage A) → ℂ → ℂ),
      IsTeichmullerMap (((MarkedStructure.base S).puncturedMarking A).symm.trans (m.puncturedMarking A))
        q r (teichRayParameter t) →
      HasRegularRayLengthBound m (((Real.exp (-(2 * (t : ℝ))) : ℝ) : ℂ) • r) t
        (foliationCoordinates A ((G.hubbardMasur O).choose
          (toPublicMarkedDifferential (MarkedStructure.base S) q hq hfin)).1)
        (foliationCoordinates A (horizontalOfHubbardMasur G (MarkedStructure.base S) q hq hfin).1)

/-- All the geometric fields used by the marked proof follow from the
public classical inputs and the regular ray length comparison. -/
theorem ClassicalGeometry.nativeMarked_of_ray_length
    (G : ClassicalGeometry P S) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hL : HasMarkedRayHeightLengthComparison A) :
    Thurston.TeichM.MarkedThurstonGeometry (A := A) hg hex := by
  refine ⟨G.nativePacking hg hex, G.nativeModulus, G.nativeStable hg hex, ?_⟩
  intro hthree e o ho
  have he := eq_baseMarkedPoint_of_finiteTypeBaseClass hg hex o ho
  subst o
  obtain ⟨Gmf⟩ := G.measuredFoliations A O (hyperbolicMarkedType_of_native hg hex)
    (positiveComplexity_of_native hg hex hthree)
  have hNorm : HasIntersectionNormBound Gmf :=
    intersection_norm_bound_of_classical_weighted_data Gmf hg hex hthree (G.extremalLength A)
  have hSim (m : MarkedStructure S) :
      HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m) :=
    G.flatGeodesics A (publicMarkedStructure m) (hyperbolicMarkedType_of_native hg hex)
  let M := nativeMeasuredFoliationGeometry hg hex Gmf hNorm hSim e hthree
  refine ⟨M, fun v hv => ?_⟩
  let q := baseMarkedQuadraticDifferential (e.symm v).1
  have hq : IsHolQuadDiff q := base_markedQD_holo
    ((admissibleQDInterior_holomorphic _).1 _ (e.symm v).2)
  have hfin : quadDiffNorm q ≠ ⊤ :=
    ((base_markedQD_norm _).trans hv).trans_ne ENNReal.one_ne_top
  exact ⟨nativeDirectionFoliations_of_ray_length (MarkedStructure.base S) Gmf q hq hfin
    (hSim _) (hL Gmf q hq hfin hSim)⟩

end TranscendentalThurston

#print axioms TranscendentalThurston.ClassicalGeometry.nativeMarked_of_ray_length