module

public import Thurston.Analysis.TransverseCovector
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

@[expose] public section

/-! # The quadratic differential's transverse density under a real derivative -/

open Complex MeasureTheory

noncomputable section

namespace Thurston

/-- The square of the transverse length of one tangent vector, independent of the
choice of square root of a quadratic differential coefficient. -/
def transverseAbsSq (q v : ℂ) : ℝ :=
  (‖q * v ^ 2‖ + (q * v ^ 2).re) / 2

/-- A defining formula valid for either square root of the coefficient. -/
theorem transverseAbsSq_of_sq (a v : ℂ) :
    transverseAbsSq (a ^ 2) v = transverseCovector a v ^ 2 := by
  unfold transverseAbsSq
  simp only [← mul_pow, transverseCovector_apply]
  generalize a * v = z
  rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, pow_two z, mul_re]
  ring

theorem transverseAbsSq_nonneg (q v : ℂ) : 0 ≤ transverseAbsSq q v := by
  have h := abs_re_le_norm (q * v ^ 2)
  have hn := (abs_le.1 h).1
  unfold transverseAbsSq
  linarith

/-- The squared Euclidean operator norm of a real covector on the complex line. -/
theorem norm_sq_real_covector (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L I ^ 2 := by
  let a : ℂ := ⟨L 1, -L I⟩
  have he : L = transverseCovector a := by
    ext z
    have hZ : z.re • (1 : ℂ) + z.im • I = z := by
      apply Complex.ext <;> simp
    conv_lhs => rw [← hZ, map_add, map_smul, map_smul]
    rw [transverseCovector_apply, mul_re]
    simp [a, smul_eq_mul]
    ring
  calc
    ‖L‖ ^ 2 = ‖a‖ ^ 2 := by rw [he, norm_transverseCovector]
    _ = L 1 ^ 2 + L I ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      dsimp [a]
      ring

/-- The squared norm of the pulled-back transverse covector, expressed by a
formula that is measurable even at zeros of the coefficient. -/
def pulledTransverseDensitySq (q : ℂ) (D : ℂ →L[ℝ] ℂ) : ℝ :=
  transverseAbsSq q (D 1) + transverseAbsSq q (D I)

theorem pulledTransverseDensitySq_of_sq (a : ℂ) (D : ℂ →L[ℝ] ℂ) :
    pulledTransverseDensitySq (a ^ 2) D = ‖(transverseCovector a).comp D‖ ^ 2 := by
  rw [norm_sq_real_covector, pulledTransverseDensitySq, transverseAbsSq_of_sq,
    transverseAbsSq_of_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

theorem pulledTransverseDensitySq_nonneg (q : ℂ) (D : ℂ →L[ℝ] ℂ) :
    0 ≤ pulledTransverseDensitySq q D :=
  add_nonneg (transverseAbsSq_nonneg q _) (transverseAbsSq_nonneg q _)

/-- Measurable chart coefficients and derivatives give a measurable squared density. -/
theorem measurable_pulledTransverseDensitySq {X : Type*} [MeasurableSpace X]
    {q : X → ℂ} {D : X → ℂ →L[ℝ] ℂ} (hq : Measurable q) (hD : Measurable D) :
    Measurable (fun x => pulledTransverseDensitySq (q x) (D x)) := by
  unfold pulledTransverseDensitySq transverseAbsSq
  fun_prop

/-- The operator-norm estimate controls the covector area by the flat density
times the squared norm of the differential of the map. -/
theorem pulledTransverseDensitySq_le (a : ℂ) (D : ℂ →L[ℝ] ℂ) :
    pulledTransverseDensitySq (a ^ 2) D ≤ ‖a ^ 2‖ * ‖D‖ ^ 2 := by
  rw [pulledTransverseDensitySq_of_sq, norm_pow, ← mul_pow, ← norm_transverseCovector a]
  exact pow_le_pow_left₀ (norm_nonneg _) ((transverseCovector a).opNorm_comp_le D) 2

/-- In a conformal coordinate change the squared transverse density is exactly
the area scale times the absolute value of the coefficient. -/
theorem pulledTransverseDensitySq_conformal (a c : ℂ) :
    pulledTransverseDensitySq (a ^ 2) (ContinuousLinearMap.mul ℝ ℂ c) = ‖a ^ 2‖ * ‖c‖ ^ 2 := by
  have h : (transverseCovector a).comp (ContinuousLinearMap.mul ℝ ℂ c) =
      transverseCovector (a * c) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', transverseCovector_apply]
    rw [mul_assoc]
  rw [pulledTransverseDensitySq_of_sq, h, norm_transverseCovector, norm_mul, mul_pow, norm_pow]

end Thurston
