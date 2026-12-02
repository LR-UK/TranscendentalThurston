module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion

@[expose] public section

/-! # The closed exterior Jordan disc in the Riemann sphere -/

open Set Function Metric Topology TauCeti Complex ComplexConjugate
noncomputable section

namespace Thurston

private theorem inversion_image_closedUnitDisc :
    OnePoint.unitCircleInversion '' (OnePoint.some '' closedBall (0 : ℂ) 1) =
      (OnePoint.some '' ball (0 : ℂ) 1)ᶜ := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨z, hz, he⟩
    have heq := (OnePoint.unitCircleInversion_coe_eq_coe_iff
      (z := z) (w := w) (mem_ball_zero_iff.1 hz).le (mem_closedBall_zero_iff.1 hw)).1 he.symm
    exact (mem_ball_zero_iff.1 hz).ne ((congrArg norm heq.2).trans heq.1)
  · intro x hx
    refine ⟨OnePoint.unitCircleInversion x, ?_, OnePoint.unitCircleInversion_unitCircleInversion x⟩
    induction x using OnePoint.rec with
    | infty => exact ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    | coe z =>
      have hz : 1 ≤ ‖z‖ := le_of_not_gt fun h =>
        hx (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
      have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz
      have hn : z ≠ 0 := norm_pos_iff.1 hp
      refine ⟨(conj z)⁻¹, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_inv, Complex.norm_conj]
        exact (inv_le_one₀ hp).2 hz
      · exact (OnePoint.unitCircleInversion_coe hn).symm

/-- The closure of the exterior of a planar Jordan curve, after
adjoining infinity, is an embedded disc with the given boundary. -/
theorem exists_closed_exterior_jordan_disc {C : Set ℂ} (hC : IsJordanCurve C) :
    ∃ Φ : ℂ → OnePoint ℂ, Continuous Φ ∧ Injective Φ ∧
      Φ '' closedBall 0 1 = (OnePoint.some '' (filledHull C \ C))ᶜ ∧
      Φ '' sphere 0 1 = OnePoint.some '' C := by
  obtain ⟨e, hS, hB, -⟩ := hC.exists_homeomorph_image_sphere
  let H := OnePoint.unitCircleInversion.trans e.onePointCongr
  let Φ : ℂ → OnePoint ℂ := H ∘ OnePoint.some
  have hImg (Q : Set ℂ) : e.onePointCongr '' (OnePoint.some '' Q) = OnePoint.some '' (e '' Q) := by
    rw [Set.image_image, Set.image_image]
    apply image_congr
    intro z hz
    exact rfl
  refine ⟨Φ, H.continuous.comp OnePoint.continuous_coe, H.injective.comp OnePoint.coe_injective, ?_, ?_⟩
  · calc
      Φ '' closedBall 0 1 = e.onePointCongr ''
          (OnePoint.unitCircleInversion '' (OnePoint.some '' closedBall 0 1)) := by
        rw [Set.image_image, Set.image_image]
        rfl
      _ = _ := by rw [inversion_image_closedUnitDisc, Homeomorph.image_compl, hImg, hB]
  · calc
      Φ '' sphere 0 1 = e.onePointCongr '' (OnePoint.some '' sphere 0 1) := by
        rw [Set.image_image]
        apply image_congr
        intro z hz
        change e.onePointCongr (OnePoint.unitCircleInversion (z : OnePoint ℂ)) = e.onePointCongr (z : OnePoint ℂ)
        rw [OnePoint.unitCircleInversion_coe_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hz)]
      _ = _ := by rw [hImg, hS]

end Thurston
