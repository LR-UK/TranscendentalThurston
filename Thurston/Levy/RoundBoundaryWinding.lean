module

public import Thurston.Levy.CapWindingDegree

@[expose] public section

/-! # Winding under radial displacement and circle reversal -/

open Set Metric Function Filter Topology
open scoped unitInterval

noncomputable section

namespace Thurston

/-- Moving a round loop through a closed annular band where its
coefficient stays nonzero preserves winding. -/
theorem nonzeroLoopDegree_eq_of_radial_displacement
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (q : ℂ → ℂ)
    (hcont : ContinuousOn q {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hnonzero : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → q z ≠ 0)
    {f g : C(Circle, {z : ℂ // z ≠ 0})}
    (hf : ∀ z : Circle, (f z : ℂ) = q ((a : ℂ) * z))
    (hg : ∀ z : Circle, (g z : ℂ) = q ((b : ℂ) * z)) :
    nonzeroLoopDegree f = nonzeroLoopDegree g := by
  let radius (t : I) := a + (t : ℝ) * (b - a)
  let w (p : I × Circle) := ((radius p.1 : ℝ) : ℂ) * (p.2 : ℂ)
  have hwBounds (p : I × Circle) : a ≤ ‖w p‖ ∧ ‖w p‖ ≤ b := by
    have hlo : a ≤ radius p.1 := le_add_of_nonneg_right
      (mul_nonneg p.1.2.1 (sub_nonneg.2 hab))
    have hhi : radius p.1 ≤ b := by
      have ht := mul_le_mul_of_nonneg_right p.1.2.2 (sub_nonneg.2 hab)
      dsimp [radius]
      linarith
    have hNorm : ‖w p‖ = radius p.1 := by
      rw [show w p = (radius p.1 : ℂ) * (p.2 : ℂ) from rfl, norm_mul, Circle.norm_coe,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.trans hlo), mul_one]
    exact hNorm ▸ ⟨hlo, hhi⟩
  have hwCont : Continuous w := by
    dsimp [w, radius]
    fun_prop
  have hQ : Continuous (q ∘ w) := continuousOn_univ.1
    (hcont.comp hwCont.continuousOn (fun p _ => hwBounds p))
  let H : f.Homotopy g :=
    { toFun := fun p => ⟨q (w p), hnonzero (w p) (hwBounds p).1 (hwBounds p).2⟩
      continuous_toFun := hQ.subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [w, radius, hf])
      map_one_left := fun z => Subtype.ext (by simp [w, radius, hg]) }
  exact nonzeroLoopDegree_eq_of_homotopic ⟨H⟩

/-- Reversing a positively oriented round circle negates its winding. -/
theorem nonzeroLoopDegree_eq_neg_of_comp_inv
    {f g : C(Circle, {z : ℂ // z ≠ 0})}
    (h : ∀ z : Circle, (f z : ℂ) = (g z⁻¹ : ℂ)) :
    nonzeroLoopDegree f = -nonzeroLoopDegree g := by
  have hExp (t : I) : Circle.expLoop (unitInterval.symm t) = (Circle.expLoop t)⁻¹ := by
    rw [Circle.expLoop_apply, Circle.expLoop_apply, unitInterval.coe_symm_eq, ← Circle.exp_neg]
    rw [show 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * t) + 2 * Real.pi by ring,
      Circle.exp_add_two_pi]
  unfold nonzeroLoopDegree
  rw [← Circle.degree_symm]
  apply Circle.degree_congr
  intro t
  change nonzeroLoopDirection f (Circle.expLoop t) =
    nonzeroLoopDirection g (Circle.expLoop (unitInterval.symm t))
  apply Circle.ext
  rw [coe_nonzeroLoopDirection, coe_nonzeroLoopDirection, h, hExp]

end Thurston
