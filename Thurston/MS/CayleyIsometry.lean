module

public import Thurston.Modulus.DiscAutConj
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section

/-! # The Cayley maps are hyperbolic isometries

For `|ζ| = 1` and real `x`, the map `M = cayleyAt ζ - x` sends the disc onto the upper half-plane.
It carries Tau Ceti's disc distance `hyperbolicDist` (curvature `-4`, `artanh` of the
pseudo-hyperbolic distance) to half of Mathlib's `UpperHalfPlane.dist`.

* `pseudoHyperbolicExpr_eq_cayleyAt`: `|z - w| / |1 - w̄z| = |Mz - Mw| / |Mz - conj(Mw)|`.
* `hyperbolicDist_eq_half_dist_cayleyAt`: `hyperbolicDist z w = dist_ℍ(Mz, Mw) / 2`, via
  Mathlib's `UpperHalfPlane.tanh_half_dist`.

These are the maps produced by `exists_halfPlane_conj`.
-/

open Set Metric Complex TauCeti

noncomputable section

namespace Thurston

variable {ζ z w : ℂ} {x : ℝ}

/-- The pseudo-hyperbolic distance in Cayley coordinates. -/
theorem pseudoHyperbolicExpr_eq_cayleyAt (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (x : ℝ) :
    pseudoHyperbolicExpr z w =
      ‖(cayleyAt ζ z - x) - (cayleyAt ζ w - x)‖ /
        ‖(cayleyAt ζ z - x) - (starRingEnd ℂ) (cayleyAt ζ w - x)‖ := by
  have hz' := sub_ne_zero_of_norm hζ hz
  have hw' := sub_ne_zero_of_norm hζ hw
  have hwc : (starRingEnd ℂ) ζ - (starRingEnd ℂ) w ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 hw'
  have hζζ : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hζ]; norm_num
  have hnum : (cayleyAt ζ z - x) - (cayleyAt ζ w - x) =
      2 * I * ζ * (z - w) / ((ζ - z) * (ζ - w)) := by
    unfold cayleyAt; field_simp; ring
  have hden : (cayleyAt ζ z - x) - (starRingEnd ℂ) (cayleyAt ζ w - x) =
      2 * I * (1 - (starRingEnd ℂ) w * z) / ((ζ - z) * ((starRingEnd ℂ) ζ - (starRingEnd ℂ) w)) := by
    unfold cayleyAt
    simp only [map_sub, map_div₀, map_mul, map_add, conj_I, conj_ofReal]
    field_simp
    linear_combination (2 * I) * hζζ
  rw [hnum, hden, pseudoHyperbolicExpr_def]
  simp only [norm_div, norm_mul, hζ]
  have hcw : ‖(starRingEnd ℂ) ζ - (starRingEnd ℂ) w‖ = ‖ζ - w‖ := by
    rw [← map_sub, Complex.norm_conj]
  rw [hcw]
  have h1 : 0 < ‖ζ - z‖ := norm_pos_iff.2 hz'
  have h2 : 0 < ‖ζ - w‖ := norm_pos_iff.2 hw'
  have h3 : 0 < ‖(2 : ℂ)‖ * ‖I‖ := by simp
  field_simp

/-- `cayleyAt ζ - x` maps the disc into `ℍ`. -/
theorem cayleyAt_sub_im_pos (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) (x : ℝ) :
    0 < (cayleyAt ζ z - x).im := by
  rw [sub_im, ofReal_im, sub_zero]; exact cayleyAt_mem hζ hz

/-- **The Cayley maps are isometries:** `hyperbolicDist z w = dist_ℍ(Mz, Mw) / 2`. -/
theorem hyperbolicDist_eq_half_dist_cayleyAt (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (x : ℝ) :
    hyperbolicDist z w =
      dist (⟨cayleyAt ζ z - x, cayleyAt_sub_im_pos hζ hz x⟩ : UpperHalfPlane)
        ⟨cayleyAt ζ w - x, cayleyAt_sub_im_pos hζ hw x⟩ / 2 := by
  rw [hyperbolicDist_def, pseudoHyperbolicExpr_eq_cayleyAt hζ hz hw x,
    ← dist_eq_norm, ← dist_eq_norm]
  have := UpperHalfPlane.tanh_half_dist
    (⟨cayleyAt ζ z - x, cayleyAt_sub_im_pos hζ hz x⟩ : UpperHalfPlane)
    ⟨cayleyAt ζ w - x, cayleyAt_sub_im_pos hζ hw x⟩
  rw [← Real.artanh_tanh (dist _ _ / 2), this]

end Thurston
