module

public import Thurston.Modulus.CurveModulus
public import Thurston.Topology.AnnulusNearCore

@[expose] public section

/-! # Rescaling and reversing round analytic collars -/

open Set Function Metric LiZhongQC

noncomputable section

namespace Thurston

/-- A round annulus can be rescaled so that a given central circle has
radius one. One may decide independently which half faces the annulus. -/
theorem exists_normalized_round_collar {a ρ b : ℝ} (ha : 0 < a)
    (haρ : a < ρ) (hρb : ρ < b) (direct : Bool) :
    ∃ l u : ℝ, 0 < l ∧ l < 1 ∧ 1 < u ∧ ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (annulus l u) ∧ InjOn g (annulus l u) ∧
      MapsTo g (annulus l u) (annulus a b) ∧ g '' sphere 0 1 = sphere 0 ρ ∧
      ∀ z ∈ annulus l u, (if direct then ρ < ‖g z‖ else ‖g z‖ < ρ) ↔ 1 < ‖z‖ := by
  have hρ : 0 < ρ := ha.trans haρ
  have hb : 0 < b := hρ.trans hρb
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hNorm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  cases direct
  · let l := ρ / b
    let u := ρ / a
    let g (z : ℂ) := (ρ : ℂ) / z
    have hl₀ : 0 < l := div_pos hρ hb
    have hl₁ : l < 1 := (div_lt_one hb).2 hρb
    have hu₁ : 1 < u := (one_lt_div ha).2 haρ
    have hGnorm (z : ℂ) : ‖g z‖ = ρ / ‖z‖ := by dsimp [g]; rw [norm_div, hNorm]
    refine ⟨l, u, hl₀, hl₁, hu₁, g, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact ((differentiableAt_const _).div differentiableAt_id
        (norm_pos_iff.1 (hl₀.trans hz.1))).differentiableWithinAt
    · intro z _ w _ he
      exact inv_injective (mul_left_cancel₀ hρC (by simpa only [g, div_eq_mul_inv] using he))
    · intro z hz
      have hz₀ := hl₀.trans hz.1
      show a < ‖g z‖ ∧ ‖g z‖ < b
      rw [hGnorm, lt_div_iff₀ hz₀, div_lt_iff₀ hz₀]
      have h₁ := (div_lt_iff₀ hb).1 hz.1
      have h₂ := (lt_div_iff₀ ha).1 hz.2
      exact ⟨by simpa only [mul_comm] using h₂, by simpa only [mul_comm] using h₁⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm, hGnorm, mem_sphere_zero_iff_norm.1 hz, div_one]
      · intro hw
        have hw' := mem_sphere_zero_iff_norm.1 hw
        have hw₀ : w ≠ 0 := norm_pos_iff.1 (hw'.symm ▸ hρ)
        refine ⟨g w, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
        · rw [hGnorm, hw', div_self hρ.ne']
        · dsimp [g]
          field_simp
    · intro z hz
      change ‖g z‖ < ρ ↔ 1 < ‖z‖
      rw [hGnorm, div_lt_iff₀ (hl₀.trans hz.1)]
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hρ : ρ * 1 < ρ * ‖z‖ ↔ 1 < ‖z‖)
  · let l := a / ρ
    let u := b / ρ
    let g (z : ℂ) := (ρ : ℂ) * z
    have hl₀ : 0 < l := div_pos ha hρ
    have hl₁ : l < 1 := (div_lt_one hρ).2 haρ
    have hu₁ : 1 < u := (one_lt_div hρ).2 hρb
    have hGnorm (z : ℂ) : ‖g z‖ = ρ * ‖z‖ := by dsimp [g]; rw [norm_mul, hNorm]
    refine ⟨l, u, hl₀, hl₁, hu₁, g, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((differentiable_const _).mul differentiable_id).differentiableOn
    · exact fun _ _ _ _ h => mul_left_cancel₀ hρC h
    · intro z hz
      show a < ‖g z‖ ∧ ‖g z‖ < b
      rw [hGnorm, mul_comm ρ ‖z‖]
      exact ⟨(div_lt_iff₀ hρ).1 hz.1, (lt_div_iff₀ hρ).1 hz.2⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm, hGnorm, mem_sphere_zero_iff_norm.1 hz, mul_one]
      · intro hw
        refine ⟨w / ρ, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
        · rw [norm_div, hNorm, mem_sphere_zero_iff_norm.1 hw, div_self hρ.ne']
        · dsimp [g]
          field_simp
    · intro z _
      change ρ < ‖g z‖ ↔ 1 < ‖z‖
      rw [hGnorm]
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hρ : ρ * 1 < ρ * ‖z‖ ↔ 1 < ‖z‖)

end Thurston
