module

public import Thurston.PartialMap.ClosedLiftHomotopy
public import Thurston.Obstruction.RoundAnnulus
public import Thurston.Cylinder.CaseERay
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # A finite closed core lift extends over a conformal annulus -/

open Set Function Filter Complex Topology Metric LiZhongQC
open scoped Manifold ContDiff unitInterval ENNReal

noncomputable section

namespace Thurston

/-- The angular coordinate of a nonzero complex number. -/
def discAngle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.2 hz)])⟩

@[simp]
theorem coe_discAngle {z : ℂ} {hz : z ≠ 0} :
    (discAngle z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- The angular coordinate of a positive integral power is the corresponding circle power. -/
theorem discAngle_pow (z : ℂ) (hz : z ≠ 0) (d : ℕ) :
    discAngle (z ^ d) (pow_ne_zero _ hz) = circlePower (d : ℤ) (discAngle z hz) := by
  apply Subtype.ext
  change z ^ d / (‖z ^ d‖ : ℂ) = (((discAngle z hz) ^ (d : ℤ) : Circle) : ℂ)
  rw [zpow_natCast, Circle.coe_pow, coe_discAngle, div_pow, norm_pow]
  push_cast
  rfl

/-- Multiplying a unit vector by a positive real number changes only its radius. -/
theorem discAngle_scale (r : ℝ) (hr : 0 < r) (t : Circle) :
    discAngle ((r : ℂ) * t) (mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero t)) = t := by
  apply Subtype.ext
  rw [coe_discAngle, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne')

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

namespace ConfAnnulus

variable (A : ConfAnnulus X)

/-- The preimage radii for the positive degree-`d` power map. -/
def rootRadius (r : ℝ) (d : ℕ) : ℝ := r ^ ((d : ℝ)⁻¹)

theorem rootRadius_pos (r : ℝ) (hr : 0 < r) (d : ℕ) : 0 < rootRadius r d :=
  Real.rpow_pos_of_pos hr _

theorem rootRadius_lt {r s : ℝ} (hr : 0 < r) (hrs : r < s) {d : ℕ} (hd : 0 < d) :
    rootRadius r d < rootRadius s d :=
  Real.rpow_lt_rpow hr.le hrs (inv_pos.2 (by exact_mod_cast hd))

theorem rootRadius_pow (r : ℝ) (hr : 0 < r) {d : ℕ} (hd : 0 < d) :
    rootRadius r d ^ d = r := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [rootRadius, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, inv_mul_cancel₀ hd', Real.rpow_one]

/-- The round degree-`d` domain maps to the downstairs annulus by the power map. -/
theorem pow_mem_dom {d : ℕ} (hd : 0 < d) {z : ℂ}
    (hz : z ∈ annulus (rootRadius A.r₁ d) (rootRadius A.r₂ d)) : z ^ d ∈ A.dom := by
  change A.r₁ < ‖z ^ d‖ ∧ ‖z ^ d‖ < A.r₂
  rw [norm_pow, ← rootRadius_pow A.r₁ A.pos hd,
    ← rootRadius_pow A.r₂ (A.pos.trans A.lt) hd]
  exact ⟨pow_lt_pow_left₀ hz.1 (rootRadius_pos A.r₁ A.pos d).le hd.ne',
    pow_lt_pow_left₀ hz.2 (norm_nonneg z) hd.ne'⟩

/-- Radial interpolation inside a conformal annulus from the core to a point. -/
def radialAt (t : I) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0 else
    (((1 - (t : ℝ)) * A.coreRadius + (t : ℝ) * ‖z‖ : ℝ) : ℂ) * (discAngle z hz : ℂ)

theorem radialAt_eq (t : I) {z : ℂ} (hz : z ≠ 0) :
    A.radialAt t z =
      (((1 - (t : ℝ)) * A.coreRadius + (t : ℝ) * ‖z‖ : ℝ) : ℂ) * (discAngle z hz : ℂ) :=
  dite_eq_right hz

theorem radialAt_mem (t : I) {z : ℂ} (hz : z ∈ A.dom) : A.radialAt t z ∈ A.dom := by
  have hzn : z ≠ 0 := norm_pos_iff.1 (A.pos.trans hz.1)
  have hlen : (1 - (t : ℝ)) * A.coreRadius + (t : ℝ) * ‖z‖ ∈ Ioo A.r₁ A.r₂ :=
    (convex_Ioo A.r₁ A.r₂) A.coreRadius_mem hz
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  rw [radialAt_eq A t hzn]
  exact A.mem_dom_of_norm hlen _

@[simp]
theorem radialAt_one {z : ℂ} (hz : z ≠ 0) : A.radialAt 1 z = z := by
  rw [radialAt_eq A 1 hz, coe_discAngle]
  simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  field_simp [hn]

theorem continuous_radialAt : Continuous (fun p : I × A.dom => A.radialAt p.1 p.2) := by
  have hn (p : I × A.dom) : (p.2 : ℂ) ≠ 0 := norm_pos_iff.1 (A.pos.trans p.2.2.1)
  simp_rw [radialAt_eq A _ (hn _), coe_discAngle]
  have h₁ : Continuous (fun p : I × A.dom => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : I × A.dom => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hd : ∀ p : I × A.dom, (‖(p.2 : ℂ)‖ : ℂ) ≠ 0 := fun p => by
    exact_mod_cast norm_ne_zero_iff.2 (hn p)
  exact (Complex.continuous_ofReal.comp (((continuous_const.sub h₁).mul continuous_const).add
    (h₁.mul h₂.norm))).mul (h₂.div (Complex.continuous_ofReal.comp h₂.norm) hd)

end ConfAnnulus

end Thurston
