module

public import Thurston.Challenge.ClassicalInputs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Set Topology
open scoped ENNReal NNReal

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {A : Set S} {O : MarkedSurface P S}

def HasIntersectionNormBound (G : MeasuredFoliationGeometry P A O) : Prop :=
  ∀ (X : MarkedSurface P S) (F H : MeasuredFoliation P O A),
    G.intersection F H ^ 2 ≤ foliationNormSq P X F.1 * foliationNormSq P X H.1

/-- The dual norm estimate makes every intersection value finite. -/
theorem MeasuredFoliationGeometry.intersection_ne_top
    (G : MeasuredFoliationGeometry P A O) (hNorm : HasIntersectionNormBound G) (F H : MeasuredFoliation P O A) :
    G.intersection F H ≠ ⊤ := by
  have h := hNorm O F H
  have hFinite := ENNReal.mul_ne_top F.2.2 H.2.2
  intro hTop
  rw [hTop] at h
  have hEq : (⊤ : ℝ≥0∞) ^ (2 : ℕ) = ⊤ := by simp
  rw [hEq] at h
  exact hFinite (top_le_iff.1 h)

theorem MeasuredFoliationGeometry.continuous_realIntersection
    (G : MeasuredFoliationGeometry P A O) (hNorm : HasIntersectionNormBound G) :
    Continuous (fun p : MeasuredFoliation P O A × MeasuredFoliation P O A =>
      (G.intersection p.1 p.2).toReal) := by
  change Continuous (ENNReal.toReal ∘
    (fun p : MeasuredFoliation P O A × MeasuredFoliation P O A => G.intersection p.1 p.2))
  apply continuous_iff_continuousAt.2
  intro p
  have hInner : ContinuousAt
      (fun q : MeasuredFoliation P O A × MeasuredFoliation P O A =>
        G.intersection q.1 q.2) p := G.continuous_intersection.continuousAt
  exact ContinuousAt.comp (f := fun q : MeasuredFoliation P O A × MeasuredFoliation P O A =>
      G.intersection q.1 q.2) (ENNReal.continuousAt_toReal (G.intersection_ne_top hNorm p.1 p.2)) hInner

theorem MeasuredFoliationGeometry.realIntersection_le_norms
    (G : MeasuredFoliationGeometry P A O) (hNorm : HasIntersectionNormBound G) (X : MarkedSurface P S)
    (hFinite : ∀ J : MeasuredFoliation P O A, foliationNormSq P X J.1 ≠ ⊤)
    (F H : MeasuredFoliation P O A) :
    (G.intersection F H).toReal ≤
      Real.sqrt (foliationNormSq P X F.1).toReal * Real.sqrt (foliationNormSq P X H.1).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (hFinite F) (hFinite H)) (hNorm X F H)
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at h
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact h

end TranscendentalThurston


