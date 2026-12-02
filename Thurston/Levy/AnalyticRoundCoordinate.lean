module

public import Thurston.MS.LocalInverse
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-! # Holomorphic round coordinates as partial diffeomorphisms -/

open Set Metric Filter Function Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- An open embedded holomorphic round coordinate has an analytic inverse
on its image, giving a partial diffeomorphism. -/
theorem exists_analytic_partialDiffeomorph_of_round_coordinate
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : ℂ → X} {R : ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ ball (0 : ℂ) R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hEmb : IsOpenEmbedding (fun z : ↥(ball (0 : ℂ) R) => f z)) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω,
      e.source = ball 0 R ∧ e.target = f '' ball 0 R ∧ EqOn e f (ball 0 R) := by
  let U : Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  let hU : Nonempty U := ⟨⟨0, mem_ball_self hR⟩⟩
  let e₀ := (U.openPartialHomeomorphSubtypeCoe hU).lift_openEmbedding hEmb
  let e := e₀.symm
  have he₀ : e₀.source = range (fun z : U => f z) := by
    simp [e₀, U] <;> rfl
  have heS : e.source = ball 0 R := by
    simp [e, e₀, U]
  have heT : e.target = f '' ball 0 R := by
    change e₀.source = _
    rw [he₀]
    exact (image_eq_range f (ball (0 : ℂ) R)).symm
  have hEq : EqOn e f (ball 0 R) := by
    intro z hz
    have hs : f z ∈ e₀.source := by
      rw [he₀]
      exact ⟨(⟨z, hz⟩ : U), rfl⟩
    have hz' : e₀ (f z) = z :=
      OpenPartialHomeomorph.lift_openEmbedding_apply (U.openPartialHomeomorphSubtypeCoe hU) hEmb
        (x := (⟨z, hz⟩ : U))
    change e₀.symm z = f z
    exact (congrArg e₀.symm hz'.symm).trans (e₀.left_inv hs)
  have heA : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source := by
    rw [heS]
    exact ((show MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball 0 R) from
      fun z hz => (hF z hz).mdifferentiableWithinAt).contMDiffOn isOpen_ball).congr hEq
  have heAi : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target := by
    rw [heT]
    rintro _ ⟨z, hz, rfl⟩
    have hN : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hFi : InjOn f (ball (0 : ℂ) R) := fun w hw u hu h =>
      congrArg Subtype.val (hEmb.injective (show f (⟨w, hw⟩ : U) = f (⟨u, hu⟩ : U) from h))
    obtain ⟨s, hs, hsL, hsR⟩ := MS.exists_holomorphic_localInverse
      (mem_of_superset hN hF) ⟨ball 0 R, hN, hFi⟩
    have hAna : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω s (f z) :=
      (contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 hs
    have hDomain : ∀ᶠ x in 𝓝 (f z), s x ∈ ball (0 : ℂ) R :=
      hAna.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hsL.self_of_nhds.symm ▸ hz))
    refine (hAna.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hDomain, hsR] with x hx hfx
    have hL : e (s x) = x := (hEq hx).trans hfx
    exact (congrArg e.symm hL.symm).trans (e.left_inv (heS.symm ▸ hx))
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := e.open_source
           open_target := e.open_target
           contMDiffOn_toFun := heA
           contMDiffOn_invFun := heAi }, heS, heT, hEq⟩

end Thurston
