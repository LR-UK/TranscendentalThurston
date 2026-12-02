module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Round annuli and division of modulus under power coverings (stage 5)

The round annulus `A(R) = {1 < |z| < R}` (`R > 1`) has conformal modulus `log R / (2π)`, in the
manuscript's convention: a cylinder of circumference `ℓ` and height `w` has modulus `w/ℓ`.

* `pow_mem_roundAnnulus_iff`: `z^d ∈ A(R)` iff `z ∈ A(R^{1/d})`. So `z ↦ z^d` maps
  `A(R^{1/d})` onto `A(R)`, as the `d`-fold power cover of the peripheral dichotomy
  (`peripheral_component_dichotomy`).
* `annulusModulus_rpow_inv`: the lifted annulus has modulus `m/d`. This is the covering-degree
  division of annulus modulus in stage 5 and `prop:ordinary-ray`: "an annulus of modulus `m` has
  modulus `m/d₀` on a closed lift of degree `d₀`".
-/

open Real

namespace Thurston

/-- The round annulus `{1 < |z| < R}`. -/
def roundAnnulus (R : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < R}

/-- The conformal modulus `log R / (2π)` of `{1 < |z| < R}`. -/
noncomputable def annulusModulus (R : ℝ) : ℝ := Real.log R / (2 * π)

/-- `z^d` lies in `A(R)` iff `z` lies in `A(R^{1/d})`. -/
theorem pow_mem_roundAnnulus_iff {R : ℝ} (hR : 0 < R) {d : ℕ} (hd : 0 < d) (z : ℂ) :
    z ^ d ∈ roundAnnulus R ↔ z ∈ roundAnnulus (R ^ (1 / (d : ℝ))) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  simp only [roundAnnulus, Set.mem_setOf_eq, norm_pow]
  have hone : 1 < ‖z‖ ^ d ↔ 1 < ‖z‖ := one_lt_pow_iff_of_nonneg hn hd.ne'
  have hlt : ‖z‖ ^ d < R ↔ ‖z‖ < R ^ (1 / (d : ℝ)) := by
    constructor
    · intro h
      have := Real.rpow_lt_rpow (pow_nonneg hn d) h (by positivity : (0 : ℝ) < 1 / d)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hn, mul_one_div_cancel hd', Real.rpow_one]
        at this
    · intro h
      have := pow_lt_pow_left₀ h hn hd.ne'
      rwa [← Real.rpow_natCast (R ^ (1 / (d : ℝ))), ← Real.rpow_mul hR.le,
        one_div_mul_cancel hd', Real.rpow_one] at this
  rw [hone, hlt]

/-- **Division of modulus by the degree.** -/
theorem annulusModulus_rpow_inv {R : ℝ} (hR : 0 < R) {d : ℕ} (hd : 0 < d) :
    annulusModulus (R ^ (1 / (d : ℝ))) = annulusModulus R / d := by
  simp only [annulusModulus, Real.log_rpow hR]
  field_simp

end Thurston
