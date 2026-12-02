module

public import Thurston.Levy.TiltedCylinderRayData

@[expose] public section

/-! # Returning every long flat cylinder to the initial surface -/

open Set Complex LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Every maximal cylinder on a stretched surface, in every direction,
comes from an actual maximal cylinder in a unit-norm direction at time zero. -/
theorem FlatCylChart.exists_maximal_rotation_teichStretch_preimage
    {T : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k t : ℝ}
    (hT : IsTeichmullerMap T q r k) (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {v b : ℂ} (hv : v ≠ 0) (hb : b ≠ 0) (E : FlatCylChart (v • (b • r))) (hE : E.IsMaximal) :
    ∃ (w : ℂ) (_ : ‖w‖ = 1) (D : FlatCylChart (w • q)),
      D.IsMaximal ∧ D.annulus.image = T.symm '' E.annulus.image := by
  let d : ℂ := (↑((1 + k) / (1 - k)) : ℂ) * I
  let v' := v * b / I ^ 2
  have hv' : v' ≠ 0 := div_ne_zero (mul_ne_zero hv hb) (pow_ne_zero 2 I_ne_zero)
  obtain ⟨c, hc⟩ := exists_flatCylinder_multiplier hv'
  have hd₀ : (1 + k) / (1 - k) ≠ 0 := by rw [hK]; exact Real.exp_ne_zero _
  have hd : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hd₀) I_ne_zero
  have hr : v' • (I ^ 2 • r) = v • (b • r) := by
    rw [smul_smul, smul_smul]
    exact congrArg (fun s : ℂ => s • r) (div_mul_cancel₀ _ (pow_ne_zero 2 I_ne_zero))
  have hq : (d ^ 2)⁻¹ • (d ^ 2 • q) = q := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_smul]
  have hInv : IsTeichmullerMap T.symm (I ^ 2 • r) (d ^ 2 • q) k :=
    IsTeichmullerMap.inverse_rotated hT
  have hp (F : FlatCylChart (v' • (I ^ 2 • r))) (hF : F.IsMaximal) :
      ∃ (w : ℂ) (_ : ‖w‖ = 1) (D : FlatCylChart (w • ((d ^ 2)⁻¹ • (d ^ 2 • q)))),
        D.IsMaximal ∧ D.annulus.image = T.symm '' F.annulus.image := by
    obtain ⟨w, hw, D, hD, hi, -⟩ := FlatCylChart.exists_maximal_rotation_teichStretch_image
      hInv hK hc F hF (inv_ne_zero (pow_ne_zero 2 hd))
    exact ⟨w, hw, D, hD, hi⟩
  rw [hr, hq] at hp
  exact hp E hE

end Thurston
