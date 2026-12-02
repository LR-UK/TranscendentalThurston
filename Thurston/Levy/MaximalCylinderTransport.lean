module

public import Thurston.Levy.TiltedCylinderTransport
public import Thurston.Levy.InverseTeichStretch
public import Thurston.Cylinder.ChooseOriginalCylinders

@[expose] public section

/-! # Maximal cylinders are preserved by the exact affine stretch -/

open Set Complex LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Extending a transported cylinder would also extend its inverse
image, in the original direction. Thus the affine transport preserves
maximality and its exact modulus formula applies to the full cylinder. -/
theorem FlatCylChart.exists_maximal_teichStretch_image
    {T : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k t : ℝ}
    (hT : IsTeichmullerMap T q r k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {v c : ℂ} (hvc : v * c ^ 2 = -1) (D : FlatCylChart (v • q)) (hD : D.IsMaximal) :
    let C := (Real.exp t : ℂ) * unstretch t c
    ∃ E : FlatCylChart ((-1 / C ^ 2) • r), E.IsMaximal ∧
      E.annulus.image = T '' D.annulus.image ∧
      E.annulus.mod = ENNReal.ofReal (tiltedMod (Complex.normSq c * (D.w * D.ℓ))
        (D.ℓ * c.re) (D.ℓ * c.im) t) := by
  intro C
  let K : ℝ := (1 + k) / (1 - k)
  let d := (K : ℂ) * I
  let s : ℂ := -1 / C ^ 2
  let v' := s / I ^ 2
  let c' := I * C
  let C' := (Real.exp t : ℂ) * unstretch t c'
  have hc : c ≠ 0 := by intro hz; simp [hz] at hvc
  have hC : C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (unstretch_ne_zero hc)
  have hKne : K ≠ 0 := by
    change (1 + k) / (1 - k) ≠ 0
    rw [hK]
    exact Real.exp_ne_zero _
  have hd : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hKne) I_ne_zero
  have hv' : v' * c' ^ 2 = -1 := by
    change (s / I ^ 2) * (I * C) ^ 2 = -1
    rw [mul_pow I C, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 I_ne_zero),
      div_mul_cancel₀ _ (pow_ne_zero 2 hC)]
  have hFirst : v' • (I ^ 2 • r) = s • r := by
    rw [smul_smul]
    exact congrArg (fun u : ℂ => u • r) (div_mul_cancel₀ _ (pow_ne_zero 2 I_ne_zero))
  have hC' : C' = d * c := by
    change (Real.exp t : ℂ) * unstretch t (I * C) = d * c
    rw [← teichStretch_eq_exp_mul_unstretch hT.k_lt_one hK,
      show C = teichStretch k c from (teichStretch_eq_exp_mul_unstretch hT.k_lt_one hK c).symm]
    exact teichStretch_I_teichStretch hT.k_lt_one c
  have hSecond : (-1 / C' ^ 2) • (d ^ 2 • q) = v • q := by
    rw [hC', smul_smul]
    congr 1
    field_simp [pow_ne_zero 2 hd, pow_ne_zero 2 hc]
    linear_combination -hvc
  have hInv : IsTeichmullerMap T.symm (I ^ 2 • r) (d ^ 2 • q) k := IsTeichmullerMap.inverse_rotated hT
  have hReturn (F : FlatCylChart (v' • (I ^ 2 • r))) :
      ∃ B : FlatCylChart ((-1 / C' ^ 2) • (d ^ 2 • q)),
        B.annulus.image = T.symm '' F.annulus.image := by
    obtain ⟨B, hB, -⟩ := F.exists_teichStretch_image hInv hK hv'
    exact ⟨B, hB⟩
  rw [hFirst, hSecond] at hReturn
  obtain ⟨E, hImage, hMod⟩ := D.exists_teichStretch_image hT hK hvc
  refine ⟨E, ?_, hImage, hMod⟩
  intro F hEF
  have hEF' : E.annulus.image ⊆ F.annulus.image := by
    simpa only [E.image_annulus, F.image_annulus] using hEF
  obtain ⟨B, hB⟩ := hReturn F
  have hDB : D.annulus.image ⊆ B.annulus.image := by
    rw [hB]
    intro x hx
    refine ⟨T x, hEF' (hImage.symm ▸ mem_image_of_mem T hx), T.symm_apply_apply x⟩
  have hBD := hD B (by simpa only [D.image_annulus, B.image_annulus] using hDB)
  rw [← B.image_annulus, ← D.image_annulus] at hBD
  rw [← F.image_annulus, ← E.image_annulus, hImage]
  intro y hy
  refine ⟨T.symm y, hBD ?_, T.apply_symm_apply y⟩
  rw [hB]
  exact mem_image_of_mem T.symm hy

end Thurston
