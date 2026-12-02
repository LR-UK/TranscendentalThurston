module

public import Thurston.Levy.AngularIntegralWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Smoothness of the phase of a nonzero complex function -/

open Set Filter Function Topology TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace Thurston

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The argument viewed modulo one full turn is smooth at every
nonzero complex number. -/
theorem contMDiffAt_arg_toAddCircle {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun w : ℂ => (Complex.arg w : AddCircle (2 * Real.pi))) z := by
  have hz' : z / z ∈ Complex.slitPlane := by
    rw [div_self hz]
    exact Or.inl (by simp)
  have hArg : ContDiffAt ℝ ∞ Complex.arg (z / z) := by
    have hLog : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt
    have hLogℝ : AnalyticAt ℝ Complex.log (z / z) :=
      (hLog.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz')).restrictScalars
    have he : (Complex.imCLM ∘ Complex.log) = Complex.arg := by
      funext w
      simp only [Function.comp_apply, Complex.imCLM_apply, Complex.log_im]
    rw [← he]
    exact Complex.imCLM.contDiff.contDiffAt.comp _ hLogℝ.contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.arg (w / z) + Complex.arg z) z := by
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => w / z) z := by
      simp only [div_eq_mul_inv]
      fun_prop
    have hComp : ContDiffAt ℝ ∞ (Complex.arg ∘ (fun w : ℂ => w / z)) z :=
      ContDiffAt.comp (f := fun w : ℂ => w / z) (g := Complex.arg) z hArg hd
    exact hComp.add
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.arg z) z)
  have hSmooth := (AddCircle.contMDiff_coe (2 * Real.pi) ∞).contMDiffAt.comp z hB.contMDiffAt
  refine hSmooth.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)] with w hw
  have h := Complex.arg_div_coe_angle (show w ≠ 0 from hw) hz
  change (Complex.arg w : Real.Angle) = ((Complex.arg (w / z) + Complex.arg z : ℝ) : Real.Angle)
  rw [Real.Angle.coe_add, h, sub_add_cancel]

/-- The angular phase in the winding formula is the argument modulo
one full turn of the given nonzero coefficient. -/
theorem nonzeroLoopAngularPhase_eq_arg
    (f : C(Circle, {z : ℂ // z ≠ 0})) (t : AddCircle (1 : ℝ)) :
    nonzeroLoopAngularPhase f t =
      (Complex.arg (f (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) t) : ℂ) : AddCircle (2 * Real.pi)) := by
  let p : Circle := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) t
  let w : ℂ := (f p : ℂ)
  have hw : w ≠ 0 := (f p).2
  apply (AddCircle.homeomorphCircle Real.two_pi_pos.ne').injective
  apply Subtype.ext
  change ((AddCircle.homeomorphCircle Real.two_pi_pos.ne'
    ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (nonzeroLoopDirection f p))) : ℂ) =
    (AddCircle.homeomorphCircle Real.two_pi_pos.ne'
      ((Complex.arg w : ℝ) : AddCircle (2 * Real.pi)) : ℂ)
  rw [Homeomorph.apply_symm_apply, coe_nonzeroLoopDirection, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
  apply (div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))).2
  calc
    w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    _ = _ := mul_comm _ _

end Thurston
