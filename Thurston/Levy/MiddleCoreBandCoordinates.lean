module

public import Thurston.Levy.ConformalFlatBand
public import Thurston.Cylinder.CoreDegree
public import Thurston.Topology.AnnulusNearCore

@[expose] public section

/-! # Orienting a common annular chart toward the two middle flat cores -/

open Set Function Metric Complex LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Reversing the annular coordinate interchanges its two core circles. -/
def ConformalBandBetweenFlatCores.symm {q : X → ℂ → ℂ} {v w : ℂ}
    {D : FlatCylChart (v • q)} {E : FlatCylChart (w • q)}
    (B : ConformalBandBetweenFlatCores D E) : ConformalBandBetweenFlatCores E D := by
  have hi : 0 < B.inner := B.low_pos.trans B.low_inner
  have ho : 0 < B.outer := hi.trans B.inner_outer
  have hh : 0 < B.high := ho.trans B.outer_high
  have hInv : MapsTo (fun z : ℂ => z⁻¹) (annulus B.high⁻¹ B.low⁻¹) (annulus B.low B.high) := by
    intro z hz
    have hz₀ : 0 < ‖z‖ := (inv_pos.2 hh).trans hz.1
    change B.low < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < B.high
    rw [norm_inv]
    exact ⟨inv_inv B.low ▸ (inv_lt_inv₀ (inv_pos.2 B.low_pos) hz₀).2 hz.2,
      inv_inv B.high ▸ (inv_lt_inv₀ hz₀ (inv_pos.2 hh)).2 hz.1⟩
  refine ⟨B.high⁻¹, B.outer⁻¹, B.inner⁻¹, B.low⁻¹, inv_pos.2 hh,
    (inv_lt_inv₀ hh ho).2 B.outer_high, (inv_lt_inv₀ ho hi).2 B.inner_outer,
    (inv_lt_inv₀ hi B.low_pos).2 B.low_inner,
    (fun z => B.e z⁻¹), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz₀ := norm_pos_iff.1 ((inv_pos.2 hh).trans hz.1)
    exact (B.holomorphic _ (hInv hz)).comp z (differentiableAt_id.inv hz₀).mdifferentiableAt
  · exact fun _ hx _ hy he => inv_injective (B.injective (hInv hx) (hInv hy) he)
  · intro z hz
    apply B.outer_core (z := z⁻¹)
    rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.1 hz, inv_inv]
  · intro z hz
    apply B.inner_core (z := z⁻¹)
    rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.1 hz, inv_inv]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Choose the radial circle in an annular coordinate corresponding to
the horizontal loop at half the cylinder height. -/
theorem FlatCylChart.exists_middle_radial_core {q : X → ℂ → ℂ} (D : FlatCylChart q) :
    ∃ ρ : ℝ, D.annulus.r₁ < ρ ∧ ρ < D.annulus.r₂ ∧
      ∀ z ∈ sphere (0 : ℂ) ρ, ∃ t ∈ flatStrip D.w, t.im = D.w / 2 ∧ D.F t = D.annulus.e z := by
  let s := -(2 * Real.pi * (D.w / 2) / D.ℓ)
  have hw : D.w / 2 ∈ Ioo 0 D.w := ⟨by linarith [D.hw], by linarith [D.hw]⟩
  have hs : D.annulus.r₁ < Real.exp s ∧ Real.exp s < D.annulus.r₂ := by
    change Real.exp (-(2 * Real.pi * D.w / D.ℓ)) < Real.exp s ∧ Real.exp s < 1
    refine ⟨Real.exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right ?_ D.hℓ)),
      Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (div_pos (mul_pos Real.two_pi_pos hw.1) D.hℓ))⟩
    exact mul_lt_mul_of_pos_left hw.2 Real.two_pi_pos
  refine ⟨Real.exp s, hs.1, hs.2, ?_⟩
  intro z hz
  have hz' : z ∈ D.annulus.dom := by
    have h := mem_sphere_zero_iff_norm.1 hz
    exact ⟨h ▸ hs.1, h ▸ hs.2⟩
  let y := Complex.log z
  have h₀ : z ≠ 0 := norm_pos_iff.1 (D.annulus.pos.trans hz'.1)
  have hy : Complex.exp y = z := Complex.exp_log h₀
  have hStrip := D.strip_of_log y (hy.symm ▸ hz')
  have hCoeff : (D.ℓ : ℂ) * y / (2 * Real.pi * I) =
      ((D.ℓ / (2 * Real.pi) : ℝ) : ℂ) * y / I := by
    push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hCoeff] at hStrip
  refine ⟨((D.ℓ / (2 * Real.pi) : ℝ) : ℂ) * y / Complex.I, ?_, ?_, ?_⟩
  · exact hStrip.1
  · show (((D.ℓ / (2 * Real.pi) : ℝ) : ℂ) * y / I).im = D.w / 2
    rw [div_I, mul_assoc, neg_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hyRe : y.re = s := by
      apply Real.exp_injective
      rw [← Complex.norm_exp, hy]
      exact mem_sphere_zero_iff_norm.1 hz
    rw [mul_im, I_im, I_re, mul_zero, add_zero, mul_one, hyRe]
    dsimp [s]
    field_simp [D.hℓ.ne', Real.pi_ne_zero]
  · simpa [hy] using hStrip.2

end Thurston
