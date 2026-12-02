module

public import LiZhongQC.Ch02.S13_Representation
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

@[expose] public section

open Set MeasureTheory LiZhongQC ContinuousLinearMap

noncomputable section

namespace Thurston

/-- The two coordinate partials of a real-linear map recover the
complex-linear coefficient used in the analytic definition. -/
theorem genDz_of_realLinearMap (D : ℂ →L[ℝ] ℂ) :
    genDz (fun _ => D 1) (fun _ => D Complex.I) 0 = D.complexLinearPart 1 := by
  rw [complexLinearPart_apply]
  simp [genDz, Complex.real_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The same identity for the complex-antilinear part. -/
theorem genDzbar_of_realLinearMap (D : ℂ →L[ℝ] ℂ) :
    genDzbar (fun _ => D 1) (fun _ => D Complex.I) 0 = D.complexAntilinearPart 1 := by
  rw [complexAntilinearPart_apply]
  simp [genDzbar, Complex.real_smul, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_add]

/-- On the complex line the operator norm of a complex-linear map is
the norm of its value at one. -/
theorem complex_opNorm_eq_norm_apply_one (L : ℂ →L[ℂ] ℂ) : ‖L‖ = ‖L 1‖ := by
  apply le_antisymm
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro z
    have hz : L z = z * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul z (1 : ℂ)
    rw [hz, norm_mul, mul_comm]
  · simpa using L.le_opNorm (1 : ℂ)

/-- The operator-norm inequality yields the scalar Beltrami inequality
for the partial derivatives used by the geometric criterion. -/
theorem norm_genDzbar_le_of_complexPartBound {D : ℂ →L[ℝ] ℂ} {k : ℝ}
    (h : ‖D.complexAntilinearPart‖ ≤ k * ‖D.complexLinearPart‖) :
    ‖genDzbar (fun _ => D 1) (fun _ => D Complex.I) 0‖ ≤
      k * ‖genDz (fun _ => D 1) (fun _ => D Complex.I) 0‖ := by
  rw [genDzbar_of_realLinearMap, genDz_of_realLinearMap, ← complex_opNorm_eq_norm_apply_one]
  have hAnti : ‖D.complexAntilinearPart 1‖ ≤ ‖D.complexAntilinearPart‖ := by
    simpa using D.complexAntilinearPart.le_opNorm (1 : ℂ)
  exact hAnti.trans h


/-- The operator-norm bound gives the geometric quasiconformal inequality
once the coordinate partials have the required local smooth approximants. -/
theorem isKQC_of_genPartials_of_complexPartBound {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hHomeo : IsHomeomorphOnto f D (f '' D))
    {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (F : ℂ → ℂ →L[ℝ] ℂ)
    (hX : AEStronglyMeasurable (fun z => F z 1) (volume.restrict D))
    (hY : AEStronglyMeasurable (fun z => F z Complex.I) (volume.restrict D))
    (hPartials : HasGenPartials f (fun z => F z 1) (fun z => F z Complex.I) D 2)
    (hBound : ∀ᵐ z ∂volume.restrict D,
      ‖(F z).complexAntilinearPart‖ ≤ k * ‖(F z).complexLinearPart‖) :
    IsKQC f D ((1 + k) / (1 - k)) := by
  let g (z : ℂ) := F z 1
  let h (z : ℂ) := F z Complex.I
  let u := genDz g h
  let v := genDzbar g h
  let μ (z : ℂ) := v z / u z
  have hG : AEStronglyMeasurable g (volume.restrict D) := hX
  have hH : AEStronglyMeasurable h (volume.restrict D) := hY
  have hμ : AEStronglyMeasurable μ (volume.restrict D) := by
    apply AEMeasurable.aestronglyMeasurable
    have hI : AEMeasurable (fun z => Complex.I * h z) (volume.restrict D) :=
      aemeasurable_const.mul hH.aemeasurable
    exact ((hG.aemeasurable.add hI).div aemeasurable_const).div
      ((hG.aemeasurable.sub hI).div aemeasurable_const)
  have hNorm : ∀ᵐ z ∂volume.restrict D, ‖v z‖ ≤ k * ‖u z‖ := by
    filter_upwards [hBound] with z hz
    simpa only [u, v, g, h, genDz, genDzbar] using norm_genDzbar_le_of_complexPartBound hz
  have hμBound : ∀ᵐ z ∂volume.restrict D, ‖μ z‖ ≤ k := by
    filter_upwards [hNorm] with z hz
    by_cases h0 : u z = 0
    · simpa [μ, h0] using hk₀
    · change ‖v z / u z‖ ≤ k
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.2 h0)).2 hz
  have hEq : ∀ᵐ z ∂volume.restrict D, genDzbar g h z = μ z * genDz g h z := by
    filter_upwards [hNorm] with z hz
    change v z = (v z / u z) * u z
    by_cases h0 : u z = 0
    · have hv0 : ‖v z‖ ≤ 0 := by simpa only [h0, norm_zero, mul_zero] using hz
      have hv : v z = 0 := norm_eq_zero.mp (le_antisymm hv0 (norm_nonneg _))
      simp [hv]
    · exact (div_mul_cancel₀ _ h0).symm
  exact thm10_2_isKQC_of_genHomeoSolution hD hk₀ hk₁ ⟨hμ, hμBound⟩
    ⟨hHomeo, g, h, hPartials, hEq⟩

end Thurston
