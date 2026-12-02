module

public import Thurston.Analysis.InverseSheetAngularDefect
public import Thurston.Analysis.QuadAreaScalar
public import LiZhongQC.Lemmas.FiniteTypeCover

@[expose] public section

/-! # Exact positive rescaling of the angular loss -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- A positive scalar changes area but preserves the direction of
the second quadratic coefficient. -/
theorem quadraticPhase_mul_pos_right (Q R : ℂ) {a : ℝ} (ha : 0 < a) :
    quadraticPhase Q ((a : ℂ) * R) = quadraticPhase Q R := by
  have h : quadraticProjection Q ((a : ℂ) * R) = a * quadraticProjection Q R := by
    unfold quadraticProjection
    rw [show star Q / (‖Q‖ : ℂ) * ((a : ℂ) * R) =
      (a : ℂ) * (star Q / (‖Q‖ : ℂ) * R) by ring, Complex.mul_re]
    simp
  rw [quadraticPhase, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_div_mul_left _ _ ha.ne',
    quadraticPhase]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Intrinsic phase is unchanged on the entire surface when the
source differential is multiplied by a positive real scalar. -/
theorem liftedQuadraticPhase_smul_pos_right
    (q : X → ℂ → ℂ) (r : Y → ℂ → ℂ) (G : Y → X) (V : Set Y) {a : ℝ} (ha : 0 < a) :
    liftedQuadraticPhase q ((a : ℂ) • r) G V = liftedQuadraticPhase q r G V := by
  ext y
  by_cases hy : y ∈ V
  · rw [liftedQuadraticPhase, liftedQuadraticPhase, indicator_of_mem hy, indicator_of_mem hy]
    exact quadraticPhase_mul_pos_right _ _ ha
  · simp [liftedQuadraticPhase, hy]

variable [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The scaled total angular loss equals the positive scalar times
the original total angular loss. -/
theorem scaled_integral_angular_defect_eq
    (q : X → ℂ → ℂ) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (G : Y → X) (V : Set Y) {a : ℝ} (ha : 0 < a) :
    (quadDiffNorm ((a : ℂ) • r)).toReal -
        (∫ y in V, liftedQuadraticPhase q ((a : ℂ) • r) G V y ∂quadAreaMeasure ((a : ℂ) • r)) =
      a * ((quadDiffNorm r).toReal -
        ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r) := by
  rw [liftedQuadraticPhase_smul_pos_right q r G V ha, quadAreaMeasure_smul hr,
    s82cmp_quadDiffNorm_smul r ha, Measure.restrict_smul, integral_smul_measure]
  simp only [Complex.norm_real, Real.norm_of_nonneg ha.le, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_mul,
    smul_eq_mul, mul_sub]

/-- The scaled quadratic coefficient on any actual inverse sheet
has defect at most the rescaled total angular loss. -/
theorem scaled_inverse_sheet_angular_defect_le_total
    [SecondCountableTopology X] [Nonempty X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {b : ℂ → Y} {e : ℂ → X} {D W : Set ℂ} (hD : IsOpen D)
    (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (he : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hbV : MapsTo b D V) (hbi : InjOn b D) (hproj : EqOn (G ∘ b) e D)
    (hΦm : Measurable (liftedQuadraticPhase q r G V)) {a : ℝ} (ha : 0 < a) :
    let R (z : ℂ) := pbQD ((a : ℂ) • r) b z z
    let A := ∫ z in W, ‖R z‖ - quadraticProjection (pbQD q e z z) (R z)
    0 ≤ A ∧ A ≤ a * ((quadDiffNorm r).toReal -
      ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r) := by
  have hRs : IsHolQuadDiff ((a : ℂ) • r) := (holQuadDiffSubmodule _).smul_mem _ hr
  have hRfin : quadDiffNorm ((a : ℂ) • r) ≠ ⊤ := by
    rw [s82cmp_quadDiffNorm_smul r ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrf
  have hSmeas : Measurable (liftedQuadraticPhase q ((a : ℂ) • r) G V) :=
    (liftedQuadraticPhase_smul_pos_right q r G V ha).symm ▸ hΦm
  have h := inverse_sheet_angular_defect_le_total hq hRs hRfin hV hG hD hW hWD hb he hbV hbi hproj hSmeas
  simpa only [scaled_integral_angular_defect_eq q hr G V ha] using h

end Thurston

