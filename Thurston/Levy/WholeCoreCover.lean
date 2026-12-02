module

public import Thurston.Levy.InfiniteMonodromyOrbit
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

@[expose] public section

/-! # A covering placed over a core that generates all monodromy -/

open Set Function

namespace Thurston

/-- If the map of bases is surjective on the fundamental group, a
placed cover with one point over the basepoint meets every sheet of the
connected ambient cover over that point. -/
theorem surjective_on_fibre_of_surjective_fundamentalGroup
    {P B E X : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    {p : P → B} {q : E → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {g : C(P, E)} {f : C(B, X)} (hgf : q ∘ g = f ∘ p)
    {b : B} (e : p ⁻¹' {b}) (hπ : Surjective (FundamentalGroup.map f b)) :
    ∀ y : q ⁻¹' {f b}, ∃ z : p ⁻¹' {b}, g z = y := by
  let e' : q ⁻¹' {f b} := ⟨g e, (congrFun hgf e.1).trans (congrArg f e.2)⟩
  intro y
  obtain ⟨γ, hγ⟩ := hq.exists_monodromyPerm_eq e' y
  obtain ⟨δ, rfl⟩ := hπ γ
  refine ⟨hp.monodromy δ.asHom e, ?_⟩
  have hn := IsCoveringMap.coe_monodromy_mapOfEq hp hq hgf rfl δ e e' rfl
  rw [FundamentalGroup.mapOfEq_rfl] at hn
  exact hn.symm.trans (congrArg Subtype.val hγ)

/-- A covering placed over a path-connected core that generates the
fundamental group is the whole inverse image of that core in the
connected ambient cover. This is the finite-degree use of the monodromy
argument in the essential-cap proof. -/
theorem range_eq_preimage_range_of_surjective_fundamentalGroup
    {P B E X : Type*} [TopologicalSpace P] [TopologicalSpace B] [PathConnectedSpace B]
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    {p : P → B} {q : E → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {g : C(P, E)} {f : C(B, X)} (hgf : q ∘ g = f ∘ p)
    {b : B} (e : p ⁻¹' {b}) (hπ : Surjective (FundamentalGroup.map f b)) :
    range g = q ⁻¹' range f := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨p a, (congrFun hgf a).symm⟩
  · rintro x ⟨b', hb'⟩
    let γ : Path.Homotopic.Quotient b b' := .mk (PathConnectedSpace.somePath b b')
    let x' : q ⁻¹' {f b'} := ⟨x, hb'.symm⟩
    obtain ⟨y, hy⟩ := (hq.monodromy_bijective (γ.map f)).2 x'
    obtain ⟨a, ha⟩ := surjective_on_fibre_of_surjective_fundamentalGroup hp hq hgf e hπ y
    refine ⟨hp.monodromy γ a, ?_⟩
    exact (IsCoveringMap.coe_monodromy_map hp hq hgf γ a y ha).symm.trans (congrArg Subtype.val hy)

end Thurston
