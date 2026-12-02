module

public import Thurston.MS.LiftMarkingQC
public import Thurston.Teichmuller.QCCalculus
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-! # Rigidity in a marked hyperbolic isotopy class -/

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Thurston

/-- A biholomorphic self-map isotopic to the identity relative to finite
marks is the identity when the marked complement has a disc cover. -/
theorem biholomorph_eq_refl_of_isotopicToIdRel
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X} (hA : A.Finite)
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover A π)
    {h : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X} (hiso : IsotopicToIdRel A h.toHomeomorph) :
    h = Diffeomorph.refl 𝓘(ℂ) X ω := by
  obtain ⟨F, hF, hFπ, hFdeck⟩ := MS.exists_isQCDiscHomeo_lift hπ
    (isKQuasiconformal_one_of_biholomorph h) (MS.hasDeckLift_of_isotopicToIdRel hπ hiso)
  have hbdry : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ := fun ζ hζ =>
    MS.lift_eq_self_on_circle hA hπ hF.1 (fun w hw => hF.norm_lt_one hw) hFdeck hζ
  have hFc : ContinuousOn F (ball 0 1) := hF.1.mono ball_subset_closedBall
  have hdF : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    have hnear : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    refine (hπ.differentiableAt_of_lift (hFc.continuousAt hnear) (hF.norm_lt_one hz') ?_
      ((h.mdifferentiable (by simp) _).comp z (hπ.mdiff z hz'))).differentiableWithinAt
    filter_upwards [hnear] with w hw
    exact hFπ w (mem_ball_zero_iff.1 hw)
  have heq : EqOn F id (ball (0 : ℂ) 1) := by
    apply Complex.eqOn_of_eqOn_frontier isBounded_ball
    · exact ⟨hdF, by simpa only [closure_ball _ one_ne_zero] using hF.1⟩
    · exact ⟨differentiableOn_id, continuous_id.continuousOn⟩
    · rw [frontier_ball _ one_ne_zero]
      exact fun z hz => hbdry z (mem_sphere_zero_iff_norm.1 hz)
  ext x
  change h x = x
  by_cases hx : x ∈ A
  · exact hiso.apply_eq hx
  · obtain ⟨w, hw, rfl⟩ := hπ.surj x hx
    have hFw : F w = w := heq (mem_ball_zero_iff.2 hw)
    exact (hFπ w hw).symm.trans (congrArg π hFw)

end Thurston
