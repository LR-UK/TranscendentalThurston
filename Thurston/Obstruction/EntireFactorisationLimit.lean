module

public import Thurston.Obstruction.EntireLevyCriterion
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # The omitted point is approached in an entire factorisation -/

open Set Function Topology SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

/-- A nonconstant entire function is unbounded. Its range in the
one-point compactification consequently accumulates at infinity. -/
theorem infty_mem_closure_of_entire {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hn : ∃ x y, F x ≠ F y) :
    OnePoint.infty ∈ closure (range (fun z => (F z : OnePoint ℂ))) := by
  set D := closure (range (fun z => (F z : OnePoint ℂ)))
  by_contra h
  have hD : D ⊆ range ((↑) : ℂ → OnePoint ℂ) := by
    intro y hy
    by_contra hy'
    exact h ((OnePoint.notMem_range_coe_iff.1 hy') ▸ hy)
  have hDc : IsCompact D := isClosed_closure.isCompact
  have hc := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage' hDc hD
  have hb : Bornology.IsBounded (range F) := hc.isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    exact subset_closure (mem_range_self z))
  obtain ⟨x, y, hxy⟩ := hn
  exact hxy (hF.apply_eq_apply_of_bounded hb x y)

/-- An entire factorisation in independent coordinates forces the
omitted point of the original marked sphere to be a limit of the image. -/
theorem marked_omittedPoint_mem_closure_of_entire_factorisation
    {S : Type*} [TopologicalSpace S] {f : LocalMap S} {e : S}
    (α : S ≃ₜ OnePoint ℂ) (β : f.source ≃ₜ ℂ) (hα : α e = OnePoint.infty)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hn : ∃ x y, F x ≠ F y)
    (hEq : ∀ x : f.source, α (f.map x) = (F (β x) : OnePoint ℂ)) :
    e ∈ closure (range f.map) := by
  have he : α '' range f.map = range (fun z => (F z : OnePoint ℂ)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨β x, (hEq x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨f.map (β.symm z), mem_range_self _, ?_⟩
      rw [hEq, β.apply_symm_apply]
  have h := infty_mem_closure_of_entire hF hn
  rw [← he, ← α.image_closure, ← hα] at h
  obtain ⟨x, hx, hx'⟩ := h
  exact α.injective hx' ▸ hx

/-- In entire factorisation coordinates, the marked existence criterion
is equivalent to absence of a Levy cycle. The omitted mark follows
from the entire factorisation. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_no_levy_of_entire_factorisation
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S} {e : S}
    (hsource : (f.source : Set S) = {e}ᶜ)
    (α : S ≃ₜ OnePoint ℂ) (β : f.source ≃ₜ ℂ) (hα : α e = OnePoint.infty)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hn : ∃ x y, F x ≠ F y)
    (hEq : ∀ x : f.source, α (f.map x) = (F (β x) : OnePoint ℂ))
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hinto : ∀ x : f.source, f.map x ∈ f.source)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hsing : f.singularValues ⊆ (A : Set S))
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    (hcrit : Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction hA) :
    Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasLevyCycle hA :=
  nonempty_topologicalHolomorphicRealisation_iff_no_levy_of_entire hsource β hf ho hinto hA hsing
    (marked_omittedPoint_mem_closure_of_entire_factorisation α β hα hF hn hEq) hpack hcrit

end Thurston
