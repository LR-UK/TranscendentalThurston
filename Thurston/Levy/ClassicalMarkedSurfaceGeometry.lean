module

public import Thurston.Levy.ActualCapMarkedDisjointness
public import Thurston.Levy.StableCompactComponents
public import Thurston.Levy.StableRayCollarGeometry
public import Thurston.Levy.BorderedQuadraticIndexStokes
public import Thurston.Levy.MarkedConformalBandFromIndex
public import Thurston.Teichmuller.GeodesicRayCoordinates
public import Thurston.Levy.VerticalCoreGeometry
public import Thurston.Foliation.AnnularCalibration

@[expose] public section

/-! # Classical geometry used by the marked Thurston criterion -/

open Set Filter Function Topology LiZhongQC
open scoped ContDiff Manifold ENNReal NNReal
noncomputable section
namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Stable marked subsequential compactness in punctured end
coordinates, in the form supplied by the plumbing description of
augmented Teichmüller space. There is no map dynamics in the data. -/
def HasMarkedStableDegeneration (A : Finset S) : Prop :=
  ∀ (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S),
    let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ (StableMarkedCompactParts.{u} φ) (t ∘ σ))

/-- The divisor turning formula on bordered regions of the marked surfaces. -/
structure MarkedFlatGeometry (A : Finset S) : Prop where
  bordered_index : ∀ m : MarkedStructure S, HasBorderedQuadraticIndex m.carrier

omit [ConnectedSpace S] in
/-- The bordered quadratic index on every marked structure follows
from the compact-surface Stokes theorem. -/
theorem MarkedFlatGeometry.of_compact (A : Finset S) : MarkedFlatGeometry A := by
  refine ⟨fun m => ?_⟩
  have : T2Space m.carrier := m.marking.t2Space
  have : CompactSpace m.carrier := m.marking.compactSpace
  exact @hasBorderedQuadraticIndex_of_compactSurface m.carrier _ _ _ _ _

/-- The foliation facts about one unit-area direction on the initial
surface. The upper flat-length bound uses the two transverse measured
foliations and permits arbitrarily short detours at the punctures. -/
structure MarkedDirectionFoliations
    (m₀ : MarkedStructure S) (q : puncturedOpens (m₀.markImage A) → ℂ → ℂ)
    (G : SimpleClass A → ℝ≥0∞) where
  horizontal : SimpleClass A → ℝ≥0∞
  horizontal_finite : normSq m₀ horizontal ≠ ⊤
  vertical_calibration : ∀ m : MarkedStructure S, Nonempty (AnnularFoliationRealisation G m)
  vertical_cylinder : ∀ (D : FlatCylChart q) (α : CurveRep A),
    ∀ a ∈ Ioo 0 D.w,
    (∀ t : ℝ, m₀.puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * t))) =
      D.F (((D.ℓ : ℂ) * (t : ℂ)) + (a : ℂ) * Complex.I)) →
    ∀ β, ENNReal.ofReal D.w * weightedCurve A 1 (Quotient.mk _ α) β ≤ G β
  flat_length : ∀ (m : MarkedStructure S) (t : ℝ≥0)
      (r : puncturedOpens (m.markImage A) → ℂ → ℂ),
    IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r (teichRayParameter t) →
    HasRegularRayLengthBound m (((Real.exp (-(2 * (t : ℝ))) : ℝ) : ℂ) • r) t G horizontal
end Thurston
