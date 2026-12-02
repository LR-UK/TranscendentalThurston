module

public import Thurston.Modulus.LengthArea

@[expose] public section

/-! # The squared logarithmic radial density on a round annulus -/

open Set MeasureTheory LiZhongQC
open scoped ENNReal Real

namespace Thurston

theorem lintegral_annulus_logRadialDensity_sq {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∫⁻ z in annulus r R, (ENNReal.ofReal ‖z‖⁻¹) ^ 2 =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r)) := by
  let ρ (z : ℂ) := ENNReal.ofReal ‖z‖⁻¹
  let f (z : ℂ) := ρ z ^ 2 * ENNReal.ofReal ‖z‖
  have hfm : Measurable f := ((measurable_norm.inv.ennreal_ofReal).pow_const 2).mul
    measurable_norm.ennreal_ofReal
  change ∫⁻ z in annulus r R, ρ z ^ 2 = _
  calc
    _ = ∫⁻ z in annulus r R, f z * ENNReal.ofReal (1 / ‖z‖) := by
      refine setLIntegral_congr_fun (isOpen_annulus r R).measurableSet fun z hz => ?_
      have hz₀ : 0 < ‖z‖ := hr.trans hz.1
      simp only [f, mul_assoc, ← ENNReal.ofReal_mul hz₀.le, mul_one_div_cancel hz₀.ne',
        ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ u in Ioo r R, ∫⁻ θ in Ioo (-π) π, f (Complex.polarCoord.symm (u, θ)) :=
      lintegral_annulus_mul_inv_norm hr hfm
    _ = ∫⁻ u in Ioo r R, ENNReal.ofReal (2 * π) * ENNReal.ofReal (1 / u) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu₀ : 0 < u := hr.trans hu.1
      have hθ (θ : ℝ) : f (Complex.polarCoord.symm (u, θ)) = ENNReal.ofReal (1 / u) := by
        simp only [f, ρ, polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos hu₀]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _), one_div]
        congr 1
        field_simp
      simp_rw [hθ, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [mul_comm]
      congr 2
      ring
    _ = _ := by
      have hm : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) :=
        (measurable_const.div measurable_id).ennreal_ofReal
      rw [lintegral_const_mul _ hm, lintegral_Ioo_ofReal_one_div hr hR]

end Thurston
