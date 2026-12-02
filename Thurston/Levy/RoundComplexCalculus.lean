module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # The radial and angular derivatives of a round complex circle -/

open Set Function Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Counterclockwise round parametrisation with one turn in time one. -/
def roundCircleParam (r : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (r : ℂ) * (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) t : ℂ)

theorem roundCircleParam_coe (r t : ℝ) :
    roundCircleParam r (t : AddCircle (1 : ℝ)) = circleMap 0 r ((2 * Real.pi) * t) := by
  simp only [roundCircleParam, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_one, Circle.coe_exp, circleMap, zero_add]

theorem contMDiff_roundCircleParam (r : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (roundCircleParam r) := by
  rw [← (AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  rw [show roundCircleParam r ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
    circleMap 0 r ∘ (fun t : ℝ => (2 * Real.pi) * t) from funext (roundCircleParam_coe r)]
  exact ((contDiff_circleMap 0 r).comp (contDiff_const.mul contDiff_id)).contMDiff

theorem mfderiv_roundCircleParam_apply_one (r : ℝ) (t : AddCircle (1 : ℝ)) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (roundCircleParam r) t (1 : ℝ) =
      (2 * Real.pi) • (roundCircleParam r t * Complex.I) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hDiff := (contMDiff_roundCircleParam r (s : AddCircle (1 : ℝ))).mdifferentiableAt (by simp)
  have hLift := (AddCircle.hasMFDerivAt_coe 1 s).mdifferentiableAt
  have hComp := mfderiv_comp s hDiff hLift
  rw [AddCircle.mfderiv_coe] at hComp
  have hComp₁ : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ)
      (roundCircleParam r ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) s (1 : ℝ) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (roundCircleParam r) (s : AddCircle (1 : ℝ)) (1 : ℝ) :=
    congrArg (fun A : ℝ →L[ℝ] ℂ => A (1 : ℝ)) hComp
  rw [← hComp₁, show roundCircleParam r ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
    circleMap 0 r ∘ (fun t : ℝ => (2 * Real.pi) * t) from funext (roundCircleParam_coe r)]
  have h := (hasDerivAt_circleMap 0 r ((2 * Real.pi) * s)).scomp s
    ((hasDerivAt_id s).const_mul (2 * Real.pi))
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv, roundCircleParam_coe]
  change (1 : ℝ) • (((2 * Real.pi) * 1) • (circleMap 0 r ((2 * Real.pi) * s) * Complex.I)) = _
  simp

/-- The squared norm is real-smooth. -/
theorem contDiff_complex_normSq : ContDiff ℝ ∞ Complex.normSq := by
  simp only [show (Complex.normSq : ℂ → ℝ) = fun z : ℂ => z.re * z.re + z.im * z.im from
    funext Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- The derivative of the squared norm in the radial direction. -/
theorem fderiv_complex_normSq_apply_radial (z : ℂ) :
    fderiv ℝ Complex.normSq z z = 2 * Complex.normSq z := by
  have hf : HasFDerivAt Complex.normSq (fderiv ℝ Complex.normSq z) ((1 : ℝ) • z) := by
    rw [one_smul]
    exact (contDiff_complex_normSq.differentiable (by simp) z).hasFDerivAt
  have hLin : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h := hf.comp_hasDerivAt 1 hLin
  have he : Complex.normSq ∘ (fun t : ℝ => t • z) = fun t => t ^ 2 * Complex.normSq z := by
    funext t
    simp only [Function.comp_apply, ← Complex.sq_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [he] at h
  have hh := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (Complex.normSq z))
  exact h.unique (by simpa using hh)

end Thurston
