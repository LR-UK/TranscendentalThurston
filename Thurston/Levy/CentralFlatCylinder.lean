module

public import Thurston.Levy.LongCylinder

@[expose] public section

/-! # The actual flat cylinder in a collar with a nearly constant coefficient -/

open Set Complex
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- A uniform relative error on a logarithmic collar produces a genuine
flat annulus containing the entire central subannulus. The formula on the
coordinate annulus certifies the flat metric directly. -/
theorem exists_flat_cylinder_containing_central_annulus
    {A B η : ℝ} (hwidth : A + 4 < B) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hsmall : (4 * η) * (B - A + 2 * π) < 1)
    (Φ : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hφ : DifferentiableOn ℂ (Φ ∘ exp) (strip A B))
    (hclose : ∀ w ∈ strip A B, ‖Φ (exp w) / a - 1‖ ≤ η) :
    ∃ (E : ConfAnnulus ℂ) (c : ℂ), c ≠ 0 ∧
      E.mod = ENNReal.ofReal ((B - A - 2) / (2 * π)) ∧
      LiZhongQC.annulus (Real.exp (A + 2)) (Real.exp (B - 2)) ⊆ E.e '' E.dom ∧
      E.e '' E.dom ⊆ LiZhongQC.annulus (Real.exp A) (Real.exp B) ∧
      ∀ ξ ∈ E.dom, Φ (E.e ξ) / E.e ξ ^ 2 * deriv E.e ξ ^ 2 = c / ξ ^ 2 := by
  have hAB : A < B := by linarith
  have hper : ∀ w ∈ strip A B, (Φ ∘ exp) (w + 2 * π * I) = (Φ ∘ exp) w := by
    intro w _
    change Φ (exp (w + 2 * π * I)) = Φ (exp w)
    rw [exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨F, κ, hκ, -, hF, hFi, hFp, hFd, hFφ⟩ :=
    exists_flat_coordinate hAB ha hφ hper hη hclose
  let w₀ : ℂ := ((A + B) / 2 : ℝ)
  have hw₀ : w₀ ∈ strip A B := by
    change A < w₀.re ∧ w₀.re < B
    simp only [w₀, ofReal_re]
    constructor <;> linarith
  let b := F w₀ - w₀
  let A' := A + 1 + b.re
  let B' := B - 1 + b.re
  have hA'B' : A' < B' := by dsimp [A', B']; linarith
  have hT : strip A' B' ⊆ F '' strip A B := by
    intro z hz
    apply mem_image_of_trimmed (mul_nonneg (by norm_num) hη₀) hF hFp hFd hw₀ hsmall
    change A' < z.re ∧ z.re < B' at hz
    rw [sub_re]
    dsimp [A', B'] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let c := a * κ ^ 2
  obtain ⟨E, -, -, hmod, hsub, hcoeff, hdeep⟩ :=
    exists_long_cylinder_of_periodic_flat_coordinate hF hFi hFp hA'B' hT Φ c
      (fun w hw => (hFφ w hw).symm)
  have hwidth' : B' - A' = B - A - 2 := by dsimp [A', B']; ring
  refine ⟨E, c, mul_ne_zero ha (pow_ne_zero _ hκ), hwidth' ▸ hmod, ?_, hsub, hcoeff⟩
  intro ζ hζ
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hζ.1)
  have hw : log ζ ∈ strip (A + 2) (B - 2) := by
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ₀
    exact ⟨by rw [log_re, Real.lt_log_iff_exp_lt hn]; exact hζ.1,
      by rw [log_re, Real.log_lt_iff_lt_exp hn]; exact hζ.2⟩
  have hw' : log ζ ∈ strip A B := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hdisp := (norm_sub_sub_le_uniform (mul_nonneg (by norm_num) hη₀)
    hF hFp hFd hw₀ _ hw').trans_lt hsmall
  have hreal := (abs_re_le_norm (F (log ζ) - log ζ - b)).trans_lt hdisp
  rw [sub_re, sub_re, abs_lt] at hreal
  have hFw : F (log ζ) ∈ strip A' B' := by
    change A + 1 + b.re < (F (log ζ)).re ∧ (F (log ζ)).re < B - 1 + b.re
    exact ⟨by linarith [hw.1, hreal.1], by linarith [hw.2, hreal.2]⟩
  simpa only [exp_log hζ₀] using hdeep (log ζ) hw' hFw

end Thurston
