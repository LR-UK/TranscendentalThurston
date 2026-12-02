module

public import Thurston.Levy.InfiniteMonodromyOrbit
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

@[expose] public section

/-! # A finite covering of a compact piece detects non-surjectivity on loops -/

open Set Function

noncomputable section

namespace Thurston

/-- A finite cover placed over a based map into the base of a connected
infinite cover forces the based map to omit some fundamental group element.
In the cap argument, the finite cover is the restriction of the last-step
cover to the bordered component. -/
theorem not_surjective_fundamentalGroup_of_finite_cover_placement
    {P B E X : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    {p : P → B} {q : E → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {g : C(P, E)} {f : C(B, X)} (hgf : q ∘ g = f ∘ p)
    {b : B} {x : X} (hx : f b = x) (e : p ⁻¹' {b})
    [Finite (p ⁻¹' {b})] [Infinite (q ⁻¹' {x})] :
    ¬ Surjective (FundamentalGroup.mapOfEq f hx) := by
  let ι (y : p ⁻¹' {b}) : q ⁻¹' {x} :=
    ⟨g y, (congrFun hgf y.1).trans ((congrArg f y.2).trans hx)⟩
  intro hf
  have hi := hq.infinite_range_monodromyPerm_of_surjective (ι e) hf
  apply hi.not_finite
  refine (Set.finite_range ι).subset ?_
  rintro _ ⟨γ, rfl⟩
  refine ⟨hp.monodromy γ.asHom e, Subtype.ext ?_⟩
  exact (IsCoveringMap.coe_monodromy_mapOfEq hp hq hgf hx γ e (ι e) rfl).symm

end Thurston
