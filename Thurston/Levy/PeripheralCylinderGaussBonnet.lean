module

public import Thurston.Levy.FlatCylinderDiscLift
public import Thurston.Levy.FlatGaussBonnet
public import Thurston.Obstruction.AnnularLiftBound
public import Thurston.Topology.PeripheralPlaneCover

@[expose] public section

/-! # Gauss–Bonnet at a peripheral flat core -/

open Set Metric Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Finset X}

/-- The classical angle description for a compact flat disc with
regular geodesic boundary, expressed for a finite-area quadratic
differential on the punctured surface. The interior angles are the
cone angles at the vertices of a flat triangulation. Boundary angles
are π, zeros contribute nonpositive deficit, and a simple pole has
angle π. Their sum is the flat Gauss–Bonnet formula for a disc. -/
def FlatDiscAngleFormula (q : puncturedOpens P → ℂ → ℂ) : Prop :=
  ∀ (D : FlatCylChart q) (F : ℂ → X) (a : X),
    Continuous F → InjOn F (closedBall 0 1) → IsOpen (F '' ball 0 1) →
    F '' sphere 0 1 = range (fun t => (D.annulus.core t : X)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ P → F z = a) →
    ∃ (n : ℕ) (inner : Fin n → ℝ) (poles : Finset (Fin n)), poles.card ≤ 1 ∧
      (∀ i ∈ poles, Real.pi ≤ inner i) ∧
      (∀ i ∉ poles, 2 * Real.pi ≤ inner i) ∧
      (∑ i, (2 * Real.pi - inner i)) = 2 * Real.pi

/-- A peripheral regular core bounds a disc with at most one mark.
The finite-area flat angle formula excludes that disc. The
uniformizing cover after filling a mark can be a disc or a plane. -/
theorem FlatCylChart.not_isPeripheralLoop_core_of_flatDiscAngleFormula
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    (hFill : ∀ a ∈ P,
      (∃ p : ℂ → X, MS.IsHoloDiscCover ((P : Set X) \ {a}) p) ∨
      ∃ p : ℂ → ↥(((P : Set X) \ {a})ᶜ), IsCoveringMap p ∧ Surjective p)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    (hAngle : FlatDiscAngleFormula q) :
    ¬ IsPeripheralLoop P D.annulus.core := by
  rintro ⟨a, ha, hper⟩
  have hClosed : IsClosed ((P : Set X) \ {a}) := (P.finite_toSet.subset sdiff_subset).isClosed
  have hEss := D.isEssentialLoop_core_of_holoDiscCover hπ hq
  have hSimple : IsSimpleLoop D.annulus.core := D.annulus.core_injective
  have hDisc : ∃ F : ℂ → X, Continuous F ∧ InjOn F (closedBall 0 1) ∧
      IsOpen (F '' ball 0 1) ∧ F '' sphere 0 1 = range (fun t => (D.annulus.core t : X)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ P → F z = a) := by
    rcases hFill a ha with ⟨p, hp⟩ | ⟨p, hp, hsurj⟩
    · obtain ⟨F, hF, hi, hB, hMarks, -, hOpen, -⟩ :=
        exists_disc_of_peripheral (A := (P : Set X)) ha hClosed hp D.annulus.core hSimple hEss hper
      exact ⟨F, hF, hi, hOpen, hB, hMarks⟩
    · obtain ⟨F, hF, hi, -, hOpen, hB, hMarks⟩ :=
        exists_disc_of_peripheral_of_plane_cover hClosed hp hsurj D.annulus.core hSimple hper
      exact ⟨F, hF, hi, hOpen, hB, fun z _ => hMarks z⟩
  obtain ⟨F, hF, hi, hOpen, hB, hMarks⟩ := hDisc
  obtain ⟨n, inner, poles, hCard, hPole, hOther, hDefect⟩ :=
    hAngle D F a hF hi hOpen hB hMarks
  exact false_of_geodesic_disc_with_at_most_one_simple_pole inner poles hCard hPole hOther hDefect

end Thurston

