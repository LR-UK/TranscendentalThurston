module

public import Thurston.Cylinder.CoreDegree
public import Thurston.Cylinder.ClosedLiftImages

@[expose] public section

/-! # The core circle cut out by the inverse image of a fixed horizontal core -/

open Set Function Complex Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace X] [ChartedSpace ℂ X]

/-- In a strip lift, the horizontal core is exactly the intersection of the lifted
cylinder image with the preimage of the original horizontal core. Consequently it
depends only on the two images and the chosen target core. -/
theorem range_horizontalLoop_eq_image_inter {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    (D : FlatCylChart q) (E : FlatCylChart r) (hw : E.w = D.w)
    {G : Y → X} (hproj : ∀ z ∈ flatStrip E.w, G (E.F z) = D.F z)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {α : C(Circle, Y)} {β : C(Circle, X)}
    (hα : ∀ t : ℝ, α (Circle.exp (2 * Real.pi * t)) =
      E.F ((E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I))
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I)) :
    range α = (E.F '' flatStrip E.w) ∩ G ⁻¹' range β := by
  have hexp (θ : Circle) : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = θ :=
    ⟨Complex.arg θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hstrip (ℓ t : ℝ) : (ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I ∈ flatStrip D.w := by
    change ((ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I).im ∈ Ioo 0 D.w
    simpa [Complex.add_im, Complex.mul_im] using hh
  have hrep (ℓ : ℝ) (hℓ : ℓ ≠ 0) (z : ℂ) (hz : z.im = h) :
      (ℓ : ℂ) * ((z.re / ℓ : ℝ) : ℂ) + (h : ℂ) * Complex.I = z := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_sub]
      field_simp
      simp
    · simp [Complex.add_im, Complex.mul_im, hz]
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := hexp θ
    rw [hα]
    have hz : (E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I ∈ flatStrip E.w := hw.symm ▸ hstrip _ _
    refine ⟨⟨_, hz, rfl⟩, ?_⟩
    change G (E.F _) ∈ range β
    rw [hproj _ hz]
    let w : ℂ := (E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I
    have hwim : w.im = h := by simp [w, Complex.add_im, Complex.mul_im]
    refine ⟨Circle.exp (2 * Real.pi * (w.re / D.ℓ)), ?_⟩
    rw [hβ, hrep D.ℓ D.hℓ.ne' w hwim]
  · rintro _ ⟨⟨z, hz, rfl⟩, ⟨θ, hθ⟩⟩
    obtain ⟨t, rfl⟩ := hexp θ
    rw [hβ, hproj _ hz] at hθ
    obtain ⟨m, hm⟩ := D.inj _ (hstrip D.ℓ t) z (hw ▸ hz) hθ
    have hz' : z.im = h := by
      rw [hm]
      simp [Complex.add_im, Complex.mul_im]
    refine ⟨Circle.exp (2 * Real.pi * (z.re / E.ℓ)), ?_⟩
    rw [hα, hrep E.ℓ E.hℓ.ne' z hz']

end Thurston

