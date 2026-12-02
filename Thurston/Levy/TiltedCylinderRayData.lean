module

public import Thurston.Levy.MaximalCylinderTransport
public import Thurston.Levy.FlatCylinderMaximalScale

@[expose] public section

/-! # Tilted-cylinder modulus parameters in the original ray marking -/

open Set Complex LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- A nonzero direction has a natural-coordinate multiplier whose
square changes the rotated differential back to the original one. -/
theorem exists_flatCylinder_multiplier {v : ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, v * c ^ 2 = -1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / v : ℂ) (by decide : 0 < 2)
  exact ⟨c, by rw [hc, mul_comm, div_mul_cancel₀ _ hv]⟩

/-- A purely imaginary period would be an original vertical cylinder.
The unit-norm normalization fixes its coefficient to be exactly one. -/
theorem FlatCylChart.real_multiplier_ne_zero_of_no_vertical
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : X → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    {v c : ℂ} (hv : ‖v‖ = 1) (hc : v * c ^ 2 = -1) (D : FlatCylChart (v • q)) :
    c.re ≠ 0 := by
  intro hRe
  have hNorm := congrArg norm hc
  rw [norm_mul, hv, one_mul, norm_pow, norm_neg, norm_one] at hNorm
  have hIm : c.im ^ 2 = 1 := by
    rw [← hNorm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hRe]
    ring
  have hcSq : c ^ 2 = -1 := by
    apply Complex.ext
    · rw [pow_two, mul_re, hRe, zero_mul, zero_sub, ← pow_two, hIm]
      simp
    · rw [pow_two, mul_im, hRe, zero_mul, mul_zero, add_zero]
      simp
  rw [hcSq, mul_neg_one] at hc
  have hvOne : v = 1 := neg_injective hc
  subst v
  exact hNo.false (by simpa only [one_smul] using D)

/-- Transport a maximal tilted cylinder and represent it by a
unit-norm direction for any nonzero scaling of the terminal differential. -/
theorem FlatCylChart.exists_maximal_rotation_teichStretch_image
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {T : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k t : ℝ}
    (hT : IsTeichmullerMap T q r k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {v c : ℂ} (hvc : v * c ^ 2 = -1) (D : FlatCylChart (v • q)) (hD : D.IsMaximal)
    {b : ℂ} (hb : b ≠ 0) :
    ∃ (v' : ℂ) (_ : ‖v'‖ = 1) (E : FlatCylChart (v' • (b • r))),
      E.IsMaximal ∧ E.annulus.image = T '' D.annulus.image ∧
      E.annulus.mod = ENNReal.ofReal (tiltedMod (Complex.normSq c * (D.w * D.ℓ))
        (D.ℓ * c.re) (D.ℓ * c.im) t) := by
  let C := (Real.exp t : ℂ) * unstretch t c
  let d : ℂ := (-1 / C ^ 2) / b
  have hc : c ≠ 0 := by intro hz; simp [hz] at hvc
  have hC : C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (unstretch_ne_zero hc)
  have hd : d ≠ 0 := div_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hC)) hb
  have heq : d • (b • r) = (-1 / C ^ 2) • r := by
    rw [smul_smul]
    exact congrArg (fun s : ℂ => s • r) (div_mul_cancel₀ _ hb)
  have hExact : ∃ E : FlatCylChart (d • (b • r)),
      E.IsMaximal ∧ E.annulus.image = T '' D.annulus.image ∧
      E.annulus.mod = ENNReal.ofReal (tiltedMod (Complex.normSq c * (D.w * D.ℓ))
        (D.ℓ * c.re) (D.ℓ * c.im) t) := by
    rw [heq]
    exact D.exists_maximal_teichStretch_image hT hK hvc hD
  obtain ⟨E, hMax, hImg, hMod⟩ := hExact
  obtain ⟨w, hw, E', hMax', hImg', hMod'⟩ := E.exists_maximal_norm_one_rotation hd hMax
  exact ⟨w, hw, E', hMax', hImg'.trans hImg, hMod'.trans hMod⟩

end Thurston
