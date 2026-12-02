module

public import Thurston.Teichmuller.LZBridge2
public import Thurston.Topology.HolomorphicCoverLift
public import LiZhongQC.Lemmas.LowGenusQC
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # A proper domain in a genus-one surface cannot cover a torus -/

open Set Function Filter Metric Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- An entire map into a surface with a holomorphic disc cover is
constant, by lifting to the disc and applying Liouville's theorem. -/
theorem eq_of_mdifferentiable_into_holoDiscCover
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {A : Set Y} {π : ℂ → Y} (hπ : MS.IsHoloDiscCover A π)
    {F : ℂ → Y} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hA : ∀ z, F z ∉ A)
    (z w : ℂ) : F z = F w := by
  obtain ⟨a, ha, he⟩ := hπ.surj (F 0) (hA 0)
  obtain ⟨G, hGc, hLift, -⟩ := hπ.exists_lift isOpen_univ (convex_univ (𝕜 := ℝ))
    hF.continuous.continuousOn (fun u _ => hA u) (mem_univ 0) ha he
  have hDiff (u : ℂ) : DifferentiableAt ℂ G u :=
    hπ.differentiableAt_of_lift (hGc.continuousAt univ_mem) (hLift u (mem_univ u)).1
      (Eventually.of_forall fun v => (hLift v (mem_univ v)).2) (hF u)
  have hBound : Bornology.IsBounded (range G) :=
    isBounded_ball.subset (range_subset_iff.2 fun u => mem_ball_zero_iff.2 (hLift u (mem_univ u)).1)
  rw [← (hLift z (mem_univ z)).2, ← (hLift w (mem_univ w)).2,
    (show Differentiable ℂ G from hDiff).apply_eq_apply_of_bounded hBound z w]

/-- Any nonempty open region in a genus-one surface that holomorphically
covers another genus-one surface is the whole source. A lift of the
target's universal plane cover would otherwise map the plane into the
hyperbolic once-punctured source. -/
theorem eq_univ_of_torus_covering_domain
    {S Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hS : HasGenus S 1) (hY : HasGenus Y 1)
    (U : TopologicalSpace.Opens Y) (hU : (U : Set Y).Nonempty)
    {p : U → S} (hp : IsCoveringMap p) (hHol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) :
    (U : Set Y) = univ := by
  classical
  by_contra hn
  have hNu : ¬ univ ⊆ (U : Set Y) := fun h => hn (eq_univ_of_univ_subset h)
  obtain ⟨y, -, hy⟩ := Set.not_subset.mp hNu
  have hHex : ¬ IsExceptionalType 1 ({y} : Finset Y).card 0 := by simp [IsExceptionalType]
  obtain ⟨π, hπ⟩ := MarkedStructure.exists_isHoloDiscCover_base hY hHex
  obtain ⟨L, P, hP, hPD, hPS, -⟩ := s24q_torus_cover hS
  obtain ⟨u, hu⟩ := hU
  let a : U := ⟨u, hu⟩
  obtain ⟨b, hb⟩ := hPS (p a)
  obtain ⟨F, -, hProj, hFD, -⟩ :=
    exists_holomorphic_covering_lift hp hHol ⟨P, hPD.continuous⟩ hPD b a hb.symm
  let G (z : ℂ) : Y := F z
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp hFD
  have hMaps (z : ℂ) : G z ∉ (({y} : Finset Y) : Set Y) := by
    simpa using show G z ≠ y from fun he => hy (he ▸ (F z).2)
  have hConst (z : ℂ) : P z = P b := by
    have hf := Subtype.ext (eq_of_mdifferentiable_into_holoDiscCover hπ hG hMaps z b)
    exact (congrFun hProj z).symm.trans ((congrArg p hf).trans (congrFun hProj b))
  obtain ⟨e, he, heP⟩ := hP.isLocalHomeomorph b
  have heSub : e.source ⊆ {b} := fun z hz => by
    have hEq : e z = e b := by rw [← heP]; exact hConst z
    exact e.injOn hz he hEq
  have heEq : e.source = {b} := heSub.antisymm ((singleton_subset_iff).mpr he)
  have hSing := e.open_source
  rw [heEq] at hSing
  exact not_isOpen_singleton b hSing

end Thurston

