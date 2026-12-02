module

public import Thurston.Obstruction.ConditionalMarkedThurston
public import Thurston.Levy.VerticalCoreGeometry

@[expose] public section

/-! # The vertical obstruction input from the foliation of a differential -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}


local notation "X" => puncturedOpens (MarkedStructure.markImage (MarkedStructure.base S) A)

/-- The part of measured-foliation geometry used for a vertical
cylinder. The transverse measure of a test curve is at least its
intersection with the core times the transverse height. -/
def VerticalFoliationCylinderBound (q : X → ℂ → ℂ) (G : SimpleClass A → ℝ≥0∞) : Prop :=
  ∀ (D : FlatCylChart q) (α : CurveRep A) (h : ℝ), h ∈ Ioo 0 D.w →
    (∀ t : ℝ, (MarkedStructure.base S).puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * t))) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I)) →
    ∀ β, ENNReal.ofReal D.w * weightedCurve A 1 (Quotient.mk _ α) β ≤ G β

/-- Select the actual nonempty maximal-cylinder family and use the
classical transverse-measure inequality on each of its actual cores. -/
theorem verticalCylinderGeometry_of_foliation_bound
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {G : SimpleClass A → ℝ≥0∞} (hVert : VerticalFoliationCylinderBound q G)
    (hAngle : FlatDiscAngleFormula q) (hBands : HasConformalBandsBetweenFlatCores q) :
    VerticalCylinderGeometry q G := by
  rintro ⟨B⟩
  obtain ⟨D, i, hD⟩ := exists_nonempty_maximal_vertical_family hg hex hthree (MarkedStructure.base S) hq hfin hAngle hBands B
  exact ⟨MaximalCylinderImages q, D, i, hD,
    fun j => hVert (D.chart j) (D.core j) (D.height j) (D.height_mem j) (D.core_param j)⟩

end Thurston.TeichM