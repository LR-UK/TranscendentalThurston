module

public import Thurston.Levy.RoundBoundaryWinding
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # Tangent winding under the reciprocal cap coordinate -/

open Set Function Topology

noncomputable section

namespace Thurston

/-- The coefficient of the reciprocal coordinate has the usual
derivative on the punctured plane. -/
theorem deriv_reciprocal_coordinate (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ => a / w) z = (-a) / z ^ 2 := by
  have h := ((hasDerivAt_const z a).div (hasDerivAt_id z) hz).deriv
  change deriv (fun w : ℂ => a / w) z = _ at h
  simpa only [id_eq, zero_mul, mul_one, zero_sub] using h

/-- The reciprocal cap coordinate reverses the circle parameter. The
squared tangent eliminates the sign in its pointwise evaluation, so
the resulting change in winding is exactly a reversal. -/
theorem winding_neg_of_reciprocal_cap_coordinate
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {q p : ℂ → ℂ} {u v : C(Circle, {z : ℂ // z ≠ 0})}
    (hCoeff : ∀ t : Circle,
      let z := (r : ℂ) * (t : ℂ)
      q z = p ((a : ℂ) / z) * deriv (fun w : ℂ => (a : ℂ) / w) z ^ 2)
    (hU : ∀ t : Circle, (u t : ℂ) =
      q ((r : ℂ) * (t : ℂ)) * (Complex.I * ((r : ℂ) * (t : ℂ))) ^ 2)
    (hV : ∀ t : Circle, (v t : ℂ) =
      p (((a / r : ℝ) : ℂ) * (t : ℂ)) *
        (Complex.I * (((a / r : ℝ) : ℂ) * (t : ℂ))) ^ 2) :
    nonzeroLoopDegree u = -nonzeroLoopDegree v := by
  apply nonzeroLoopDegree_eq_neg_of_comp_inv
  intro t
  let z := (r : ℂ) * (t : ℂ)
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hz : z ≠ 0 := mul_ne_zero hr₀ (Circle.coe_ne_zero t)
  have hW : ((a : ℂ) / z) = ((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ) := by
    rw [Complex.ofReal_div, Circle.coe_inv]
    dsimp [z]
    field_simp [hr₀, Circle.coe_ne_zero t]
  have h := hCoeff t
  change q z = p ((a : ℂ) / z) * deriv (fun w : ℂ => (a : ℂ) / w) z ^ 2 at h
  rw [hU t, hV t⁻¹]
  change q z * (Complex.I * z) ^ 2 =
    p (((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)) *
      (Complex.I * (((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ))) ^ 2
  rw [h, deriv_reciprocal_coordinate _ hz, ← hW, mul_assoc, ← mul_pow]
  have hTan : (-((a : ℂ)) / z ^ 2) * (Complex.I * z) =
      -(Complex.I * ((a : ℂ) / z)) := by
    field_simp [hz]
  rw [hTan, neg_sq]

end Thurston
