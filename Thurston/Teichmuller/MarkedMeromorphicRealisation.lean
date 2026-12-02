module

public import Thurston.Teichmuller.MarkedMeromorphicExpression
public import Thurston.Teichmuller.TopologicalPlaneConjugacy

@[expose] public section

/-! # A meromorphic function and its marked topological realisation -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S : Type} [TopologicalSpace S] {f : LocalMap S} {A : Set S} {a : S}

/-- A meromorphic realisation uses sphere homeomorphisms isotopic
relative to the marked points, with the source puncture at infinity. -/
def IsMarkedMeromorphicRealisation (f : LocalMap S) (A : Set S) (a : S)
    (F : ℂ → OnePoint ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
    ∃ α β : S ≃ₜ OnePoint ℂ, IsotopicToIdRel A (β.trans α.symm) ∧
      β a = OnePoint.infty ∧ ∀ z : ℂ, F z = α (f.totalize (β.symm z))

/-- Recover the marked topological model in the very coordinates in
which the given meromorphic function is written. -/
theorem IsMarkedMeromorphicRealisation.exists_topological_model
    {F : ℂ → OnePoint ℂ} (hF : IsMarkedMeromorphicRealisation f A a F)
    (hsource : (f.source : Set S) = {a}ᶜ) :
    ∃ (R : TopologicalHolomorphicRealisation f A)
      (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      e (R.markSource a) = OnePoint.infty ∧ R.planeExpression e = F := by
  obtain ⟨hF, α, β, hIso, hβ, hEq⟩ := hF
  have hfin (p : OnePoint ℂ) (hp : p ∈ β '' (f.source : Set S)) : p ≠ OnePoint.infty := by
    rintro rfl
    obtain ⟨x, hx, he⟩ := hp
    exact (show x ≠ a by simpa only [hsource, mem_compl_iff, mem_singleton_iff] using hx)
      (β.injective (he.trans hβ.symm))
  have hExpr : EqOn (α ∘ f.totalize ∘ β.symm) (F ∘ OnePoint.affineChart)
      (β '' (f.source : Set S)) := by
    intro p hp
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin p hp)
    rw [← hz]
    simpa only [Function.comp_apply, OnePoint.affineChart_coe] using (hEq z).symm
  have hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (α ∘ f.totalize ∘ β.symm)
      (β '' (f.source : Set S)) := by
    refine MDifferentiableOn.congr ?_ hExpr
    intro p hp
    have ha : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈ atlas ℂ (OnePoint ℂ) := by
      rw [← OnePoint.chartAt_coe (0 : ℂ)]
      exact chart_mem_atlas _ _
    have hs : p ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simpa only [OnePoint.affineChart_source, mem_compl_iff, mem_singleton_iff] using hfin p hp
    exact ((hF _).comp p (mdifferentiableAt_atlas ha hs)).mdifferentiableWithinAt
  let R : TopologicalHolomorphicRealisation f A := ⟨OnePoint ℂ, α, β, hIso, hHol⟩
  refine ⟨R, Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ω, hβ, funext fun z => ?_⟩
  exact (hEq z).symm

/-- A realised map on a sphere with one source puncture gives a
meromorphic realisation in the same marked class. -/
theorem HolomorphicRealisation.exists_isMarkedMeromorphicRealisation
    [T2Space S] [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (R : HolomorphicRealisation f A) (hg : HasGenus S 0)
    (hsource : (f.source : Set S) = {a}ᶜ) :
    ∃ F, IsMarkedMeromorphicRealisation f A a F := by
  have hd (x : S) : x ∈ (f.source : Set S) ↔ x ≠ a := by
    rw [hsource, mem_compl_iff, mem_singleton_iff]
  obtain ⟨α, β, F, hIso, hβ, hF, -, he⟩ := R.exists_marked_meromorphic_expression hg hd
  refine ⟨F, hF, α, β, hIso, hβ, fun z => ?_⟩
  have hx : β.symm (z : OnePoint ℂ) ∈ f.source :=
    (hd _).2 fun h => OnePoint.coe_ne_infty z
      ((β.apply_symm_apply _).symm.trans ((congrArg β h).trans hβ))
  simpa only [β.apply_symm_apply, OnePoint.affineChart_coe, f.totalize_eq hx]
    using he ⟨β.symm (z : OnePoint ℂ), hx⟩

end Thurston
