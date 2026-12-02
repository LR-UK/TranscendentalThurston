module

public import Thurston.Modulus.DiscAutConj

@[expose] public section

/-! # Klein coordinates for the hyperbolic disc -/

open Set Metric Complex ComplexConjugate Topology

noncomputable section
namespace Thurston

/-- The radial change from Poincaré disc to Klein disc coordinates. -/
def kleinDisc (z : ℂ) : ℂ :=
  (2 / (1 + normSq z) : ℝ) • z

theorem norm_kleinDisc (z : ℂ) :
    ‖kleinDisc z‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
  have h : 0 < (1 : ℝ) + ‖z‖ ^ 2 := by positivity
  rw [kleinDisc, norm_smul, Real.norm_eq_abs, ← Complex.sq_norm,
    abs_of_nonneg (div_nonneg (by norm_num) h.le)]
  ring

theorem norm_kleinDisc_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖kleinDisc z‖ < 1 := by
  rw [norm_kleinDisc, div_lt_iff₀ (by positivity : 0 < (1 : ℝ) + ‖z‖ ^ 2), one_mul]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hz.ne)]

theorem kleinDisc_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : kleinDisc z = z := by
  rw [kleinDisc, ← Complex.sq_norm, hz]
  norm_num

/-- In the Klein disc, an axis with Cayley real part `x` is a straight line. -/
theorem cayleyAt_re_eq_iff_kleinDisc {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ≠ ζ) (x : ℝ) :
    (cayleyAt ζ z).re = x ↔
      -(kleinDisc z * conj ζ).im = x * (1 - (kleinDisc z * conj ζ).re) := by
  have hζ' := normSq_eq_one_of_norm hζ
  have hd₀ : normSq (ζ - z) ≠ 0 := normSq_eq_zero.not.2 (sub_ne_zero.2 hz.symm)
  have hd : normSq (ζ - z) = 1 + normSq z - 2 * (z * conj ζ).re := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im] at hζ' ⊢
    linear_combination hζ'
  have hre : (cayleyAt ζ z).re = -(2 * (z * conj ζ).im) / normSq (ζ - z) := by
    rw [cayleyAt, div_re]
    simp only [mul_im, mul_re, conj_re, conj_im, I_re, I_im, add_re, add_im, sub_re,
      sub_im, zero_mul, one_mul, zero_sub, zero_add]
    rw [← add_div]
    congr 1
    ring
  have hval : kleinDisc z * conj ζ = ((2 / (1 + normSq z) : ℝ) : ℂ) * (z * conj ζ) := by
    rw [kleinDisc, Complex.real_smul, mul_assoc]
  have hD : 0 < (1 : ℝ) + normSq z := by
    rw [← Complex.sq_norm]
    positivity
  rw [hre, div_eq_iff hd₀, hval]
  let w := z * conj ζ
  change normSq (ζ - z) = 1 + normSq z - 2 * w.re at hd
  change -(2 * w.im) = x * normSq (ζ - z) ↔
    -(((2 / (1 + normSq z) : ℝ) : ℂ) * w).im =
      x * (1 - (((2 / (1 + normSq z) : ℝ) : ℂ) * w).re)
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, zero_add, sub_zero]
  constructor
  · intro he
    rw [hd] at he
    field_simp [hD.ne']
    linear_combination he
  · intro he
    rw [hd]
    field_simp [hD.ne'] at he
    linear_combination he

end Thurston

