module

public import Thurston.Levy.CapWindingDegree
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Integration of the angular form along a nonvanishing complex loop -/

open Set Function MeasureTheory TauCeti
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The phase of a loop on the additive circle, using period one on the
domain and period \(2\pi\) for its angle. -/
def nonzeroLoopAngularPhase (f : C(Circle, {z : ℂ // z ≠ 0})) :
    AddCircle (1 : ℝ) → AddCircle (2 * Real.pi) :=
  fun x => (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm
    (nonzeroLoopDirection f ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) x))

/-- A smooth angular phase pulls the time form back to a form whose
integral is the original loop's winding times \(2\pi\). -/
theorem integralTopForm_nonzeroLoopAngularPhase
    (f : C(Circle, {z : ℂ // z ≠ 0}))
    (hPhase : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (nonzeroLoopAngularPhase f)) :
    let φ := SmoothForm.mpullback (nonzeroLoopAngularPhase f) hPhase (AddCircle.timeForm (2 * Real.pi))
    integralTopForm (AddCircle.orientation 1) φ.1 =
      (nonzeroLoopDegree f : ℝ) * (2 * Real.pi) := by
  intro φ
  let phase := nonzeroLoopAngularPhase f
  let Q := ((↑) : ℝ → AddCircle (1 : ℝ))
  let θ := AddCircle.timeForm (2 * Real.pi)
  have hK : IsCompact (_root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) φ.1) :=
    (_root_.isClosed_tsupport _).isCompact
  have hInt : IntegrableTopForm φ.1 :=
    φ.isSmoothForm.integrableTopForm hK (Module.Basis.singleton (Fin 1) ℝ)
  have hCircle :
      integralTopForm (AddCircle.orientation 1) φ.1 = pathIntegral φ.1 Q 0 1 := by
    rw [AddCircle.integralTopForm_eq_setIntegral 1 hInt 0, pathIntegral_def,
      intervalIntegral.integral_of_le zero_le_one, zero_add, integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    simp only [Q, Manifold.curveVelocity_apply, AddCircle.mfderiv_coe]
    have hv : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = (1 : ℝ) := rfl
    exact congrArg (fun v : ℝ => φ.1 (Q t) (fun _ => v)) hv.symm
  have hAng :
      pathIntegral φ.1 Q 0 1 = pathIntegral θ.1 (phase ∘ Q) 0 1 := by
    rw [show φ.1 = mpullback 𝓘(ℝ) 𝓘(ℝ) phase θ.1 from SmoothForm.coe_mpullback _ _ _]
    exact pathIntegral_mpullback θ.1
      (fun t _ => (hPhase (Q t)).mdifferentiableAt (by simp))
      (fun t _ => (AddCircle.contMDiff_coe 1 1 t).mdifferentiableAt one_ne_zero)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (phase (Q 0))
  obtain ⟨F, ⟨-, hF'⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨phase ∘ Q, hPhase.continuous.comp (AddCircle.contMDiff_coe 1 1).continuous⟩ 0 a ha
  have hFc : Continuous (F : ℝ → ℝ) := F.continuous
  have hLift : phase ∘ Q = ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ F := hF'.symm
  have hF (t : ℝ) : phase (Q t) = (F t : AddCircle (2 * Real.pi)) := congrFun hLift t
  have hFd : ContDiff ℝ 1 F :=
    AddCircle.contDiff_of_comp_coe_eq hLift hFc (hPhase.of_le (by simp))
  have hFTC : pathIntegral θ.1 (phase ∘ Q) 0 1 = F 1 - F 0 := by
    rw [hLift]
    exact pathIntegral_comp_eq_sub_of_mpullback_eq
      ((AddCircle.contMDiff_coe (2 * Real.pi) 1).mdifferentiable one_ne_zero)
      contMDiff_id (AddCircle.mpullback_coe_timeForm (2 * Real.pi)) hFd.contMDiff 0 1
  let γ := Circle.expLoop.map (nonzeroLoopDirection f).continuous
  have hExp (t : unitInterval) : Circle.exp (F t) = γ t := by
    have hHome₁ : (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) (Q t) =
        Circle.exp (2 * Real.pi * (t : ℝ)) := by
      rw [AddCircle.homeomorphCircle_apply]
      change AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.toCircle_apply_mk, div_one]
    apply (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm.injective
    calc
      _ = (F t : AddCircle (2 * Real.pi)) := by
        rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
          div_self Real.two_pi_pos.ne', one_mul]
      _ = phase (Q t) := (hF t).symm
      _ = _ := by
        change (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm
          (nonzeroLoopDirection f ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) (Q t))) =
          (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (nonzeroLoopDirection f (Circle.expLoop t))
        rw [hHome₁, Circle.expLoop_apply]
  have hW : F 1 - F 0 = (nonzeroLoopDegree f : ℝ) * (2 * Real.pi) := by
    calc
      _ = Circle.angleChange γ := (Circle.angleChange_eq_sub γ
        (hFc.comp continuous_subtype_val) hExp).symm
      _ = _ := Circle.angleChange_eq_degree_mul γ
  exact hCircle.trans (hAng.trans (hFTC.trans hW))

end Thurston
