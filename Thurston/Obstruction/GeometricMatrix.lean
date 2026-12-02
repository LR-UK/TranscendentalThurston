module

public import Thurston.PartialMap.DescendantIntersection
public import Thurston.Foliation.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! # The geometric Thurston matrix of a family of simple classes -/

open Set Function SurfaceDynamics LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- A finite closed lift of the chosen target representative is counted once by its
image. Its class is compared in the original punctured marking. -/
def GeometricLiftsInClass (k : ℕ) (α β : CurveRep A) :=
  { L : ClosedCircleLiftImage (f.regularIterateMap (A : Set S) k) β.loop //
    UnorientedHomotopic ((regularDomainInclusion hA k).comp L.choose.loop) α.loop }

/-- The one-step matrix of reciprocal-degree sums. The target class indexes columns.
Extended entries allow for countably many distinct lift components. -/
def thurstonMatrixExtended {ι : Type*} (c : ι → CurveRep A) : Matrix ι ι ℝ≥0∞ :=
  fun i j => ∑' L : GeometricLiftsInClass hA 1 (c i) (c j),
    ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹

/-- The real matrix used after the reciprocal-degree sums have been shown finite. -/
def thurstonMatrix {ι : Type*} (c : ι → CurveRep A) : Matrix ι ι ℝ :=
  (thurstonMatrixExtended hA c).map ENNReal.toReal

/-- A family of representatives of distinct, pairwise disjoint simple classes is stable
if the essential nonperipheral one-step lifts remain in the represented family. -/
def IsStableCurveFamily {ι : Type*} (c : ι → CurveRep A) : Prop :=
  Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)) ∧
    (∀ i j, i ≠ j → loopInt (c i).loop (c j).loop = 0) ∧
    ∀ j (L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (c j).loop),
      let γ := (regularDomainInclusion hA 1).comp L.loop
      IsEssentialLoop γ → ¬ IsPeripheralLoop A γ →
      ∃ i, UnorientedHomotopic γ (c i).loop

end Thurston

