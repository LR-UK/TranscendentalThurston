module

public import Thurston.Analysis.OpenAreaFormula
public import Thurston.Cylinder.SweptArea
public import Thurston.Modulus.AnnulusLogRadiusJacobian
public import Thurston.Modulus.AnnulusRadialDensity
public import Thurston.Modulus.AnnulusRadialIntersections
public import Thurston.Modulus.AnnulusTransition
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-! # The intersection inequality for annular modulus -/

open Set Filter Topology MeasureTheory Complex LiZhongQC
open scoped Manifold ENNReal Real ContDiff

noncomputable section
namespace Thurston

private theorem annulus_intersection_arithmetic {i a b c : ℝ≥0∞}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ha' : a ≠ ⊤) (hb' : b ≠ ⊤) (hc' : c ≠ ⊤)
    (h : i * (a * b) ≤ (c * a) ^ (1 / (2 : ℝ)) * (c * b) ^ (1 / (2 : ℝ))) :
    i ^ 2 * ((a / c) * (b / c)) ≤ 1 := by
  have hp (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hs : i ^ 2 * (a * b) ^ 2 ≤ c ^ 2 * (a * b) := calc
    _ = (i * (a * b)) ^ 2 := by simp only [mul_pow]
    _ ≤ ((c * a) ^ (1 / (2 : ℝ)) * (c * b) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hp, hp]; ring
  have hcancel : i ^ 2 * (a * b) ≤ c ^ 2 :=
    (ENNReal.mul_le_mul_iff_left (mul_ne_zero ha hb) (ENNReal.mul_ne_top ha' hb')).1
      (by simpa only [pow_two, mul_assoc] using hs)
  calc
    _ = (i ^ 2 * (a * b)) / c ^ 2 := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow]; ring
    _ ≤ 1 := (ENNReal.div_le_iff (pow_ne_zero _ hc) (ENNReal.pow_ne_top hc')).2 (by simpa using hcancel)

namespace ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- The squared geometric intersection of the cores, times the product
of the moduli of two conformal annuli, is at most one. -/
theorem loopInt_sq_mul_mod_mul_mod_le_one (A B : ConfAnnulus X) :
    (loopInt A.core B.core : ℝ≥0∞) ^ 2 * (A.mod * B.mod) ≤ 1 := by
  let U := A.overlap B
  let g := A.transition B
  let h := logRadiusMap g
  let a := ENNReal.ofReal (Real.log (A.r₂ / A.r₁))
  let b := ENNReal.ofReal (Real.log (B.r₂ / B.r₁))
  let c := ENNReal.ofReal (2 * π)
  let i : ℝ≥0∞ := loopInt A.core B.core
  let R₁ := Ioo (Real.log A.r₁) (Real.log A.r₂)
  let R₂ := Ioo (Real.log B.r₁) (Real.log B.r₂)
  let R := Complex.measurableEquivRealProd ⁻¹' (R₁ ×ˢ R₂)
  have hU : IsOpen U := A.isOpen_overlap B
  have hg (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ g z := differentiableAt_transition hz
  have hg₁ (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ g z :=
    (show DifferentiableOn ℂ g U from fun w hw => (hg w hw).differentiableWithinAt).analyticAt
      (hU.mem_nhds hz)
  have nz₁ (z : ℂ) (hz : z ∈ U) : 0 < ‖z‖ := A.pos.trans hz.1.1
  have nz₂ (z : ℂ) (hz : z ∈ U) : 0 < ‖g z‖ :=
    B.pos.trans (transition_mem hz).1
  have hd : ContDiffOn ℝ 1 h U := fun z hz =>
    (contDiffAt_logRadiusMap (norm_pos_iff.1 (nz₁ z hz)) (norm_pos_iff.1 (nz₂ z hz))
      (hg₁ z hz)).contDiffWithinAt
  have hvol : volume R = a * b := by
    rw [show volume R = (volume.prod volume) (R₁ ×ˢ R₂) from
      Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv _, Measure.prod_prod]
    dsimp only [R₁, R₂]
    rw [Real.volume_Ioo, Real.volume_Ioo,
      ← Real.log_div (A.pos.trans A.lt).ne' A.pos.ne',
      ← Real.log_div (B.pos.trans B.lt).ne' B.pos.ne']
  have hi (p : ℂ) (hp : p ∈ R) : i ≤ ((U ∩ h ⁻¹' {p}).encard : ℝ≥0∞) := by
    have H := A.loopInt_le_logRadius_fiber B U g
      (fun _ hz => transition_mem hz) (fun _ hz => transition_apply hz) (fun _ hz hB => ⟨hz, hB⟩)
      (p.re, p.im) hp
    have he : U ∩ h ⁻¹' {p} =
        U ∩ (fun z => (Real.log ‖z‖, Real.log ‖g z‖)) ⁻¹' {(p.re, p.im)} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq, h]
      exact and_congr_right fun _ => by
        rw [Complex.ext_iff, logRadiusMap_re, logRadiusMap_im]
    rw [he]
    exact ENat.toENNReal_mono H
  let ρ (z : ℂ) := ENNReal.ofReal ‖z‖⁻¹
  let τ (z : ℂ) := ENNReal.ofReal (‖deriv g z‖ / ‖g z‖)
  have hUA : U ⊆ A.dom := fun _ hz => hz.1
  have hUB : g '' U ⊆ B.dom := image_subset_iff.2
    (show MapsTo g U B.dom from fun _ hz => transition_mem hz)
  have hρ₂ : ∫⁻ z in U, ρ z ^ 2 ≤ c * a :=
    (lintegral_mono_set hUA).trans_eq (lintegral_annulus_logRadialDensity_sq A.pos A.lt)
  have hτ₂ : ∫⁻ z in U, τ z ^ 2 ≤ c * b := by
    calc
      _ = ∫⁻ z in U, ‖deriv g z‖ₑ ^ 2 * ρ (g z) ^ 2 := by
        refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
        dsimp only [τ, ρ]
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _), mul_pow, ofReal_norm]
      _ = ∫⁻ w in g '' U, ρ w ^ 2 :=
        (lintegral_image_eq_of_holomorphic_injOn hU.measurableSet hg
          (A.transition_injOn B) (fun w => ρ w ^ 2)).symm
      _ ≤ c * b := (lintegral_mono_set hUB).trans_eq
        (lintegral_annulus_logRadialDensity_sq B.pos B.lt)
  have hρm : AEMeasurable ρ (volume.restrict U) := measurable_norm.inv.ennreal_ofReal.aemeasurable
  have hgm : AEMeasurable g (volume.restrict U) :=
    (show ContinuousOn g U from fun z hz => (hg z hz).continuousAt.continuousWithinAt).aemeasurable
      hU.measurableSet
  have hτm : AEMeasurable τ (volume.restrict U) :=
    (((measurable_deriv g).norm.aemeasurable).div hgm.norm).ennreal_ofReal
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U)
    (p := 2) (q := 2) (Real.holderConjugate_iff.mpr (by norm_num)) hρm hτm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  have hbound : i * (a * b) ≤ (c * a) ^ (1 / (2 : ℝ)) * (c * b) ^ (1 / (2 : ℝ)) := calc
    _ = ∫⁻ p in R, i := by rw [lintegral_const, Measure.restrict_apply_univ, hvol]
    _ ≤ ∫⁻ p in R, ((U ∩ h ⁻¹' {p}).encard : ℝ≥0∞) :=
      setLIntegral_mono' (Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)) hi
    _ ≤ ∫⁻ p, ((U ∩ h ⁻¹' {p}).encard : ℝ≥0∞) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in U, ENNReal.ofReal (fderiv ℝ h z).normDet :=
      (lintegral_normDet_fderiv_open_eq_lintegral_encard hU hd).symm
    _ ≤ ∫⁻ z in U, ρ z * τ z := by
      refine setLIntegral_mono' hU.measurableSet fun z hz => ?_
      dsimp only [ρ, τ]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖z‖⁻¹)]
      exact ENNReal.ofReal_le_ofReal (normDet_fderiv_logRadiusMap_le
        (norm_pos_iff.1 (nz₁ z hz)) (norm_pos_iff.1 (nz₂ z hz)) (hg₁ z hz))
    _ ≤ _ := hcs.trans (by gcongr)
  have ha : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (Real.log_pos ((one_lt_div A.pos).2 A.lt)))
  have hb : b ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (Real.log_pos ((one_lt_div B.pos).2 B.lt)))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 Real.two_pi_pos)
  rw [A.mod_eq, B.mod_eq, ENNReal.ofReal_div_of_pos Real.two_pi_pos,
    ENNReal.ofReal_div_of_pos Real.two_pi_pos]
  exact annulus_intersection_arithmetic ha hb hc ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hbound

end ConfAnnulus
end Thurston
