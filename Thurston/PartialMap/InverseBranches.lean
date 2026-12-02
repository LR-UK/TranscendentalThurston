module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-! # All branches of a covering over a simply connected coordinate domain -/

open Set Function Topology

namespace IsCoveringMap

variable {D E X : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X]
  [SimplyConnectedSpace D] [LocallyPathConnectedSpace D] {p : E → X}

/-- A covering over an injective parametrisation of a simply connected domain has one
inverse branch through each fibre point. The branches have disjoint images and exhaust the preimage. -/
theorem exists_inverse_branches (hp : IsCoveringMap p) (u : C(D, X)) (hu : Injective u) (a : D) :
    ∃ b : (p ⁻¹' {u a}) → C(D, E),
      (∀ i, b i a = i ∧ p ∘ b i = u ∧ Injective (b i)) ∧
      Pairwise (Disjoint on fun i => range (b i)) ∧
      (⋃ i, range (b i)) = p ⁻¹' range u := by
  classical
  choose b hb using fun i : p ⁻¹' {u a} =>
    (hp.existsUnique_continuousMap_lifts u a (i : E) (show p i = u a from i.2)).exists
  refine ⟨b, fun i => ⟨(hb i).1, (hb i).2, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    apply hu
    exact (congrFun (hb i).2 x).symm.trans ((congrArg p hxy).trans (congrFun (hb i).2 y))
  · intro i j hij
    apply disjoint_left.2
    rintro _ ⟨v, rfl⟩ ⟨w, h⟩
    have hvw : w = v := hu ((congrFun (hb j).2 w).symm.trans
      ((congrArg p h).trans (congrFun (hb i).2 v)))
    subst w
    have hji := hp.eq_of_comp_eq (b j).continuous (b i).continuous
      ((hb j).2.trans (hb i).2.symm) v h
    exact hij (Subtype.ext ((hb i).1.symm.trans ((congrFun hji a).symm.trans (hb j).1)))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hx
      exact ⟨v, (congrFun (hb i).2 v).symm⟩
    · rintro ⟨v, hv⟩
      obtain ⟨F, ⟨hFv, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts u v x hv.symm
      let i : p ⁻¹' {u a} := ⟨F a, congrFun hF a⟩
      have heq := hp.eq_of_comp_eq F.continuous (b i).continuous
        (hF.trans (hb i).2.symm) a (hb i).1.symm
      exact mem_iUnion.2 ⟨i, v, (congrFun heq v).symm.trans hFv⟩

end IsCoveringMap

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [SecondCountableTopology E]
  [TopologicalSpace X] {p : E → X}

/-- The inverse branches above a point of a second-countable covering are countable. -/
theorem countable_fibre (hp : IsCoveringMap p) (x : X) : Countable (p ⁻¹' {x}) := by
  have : DiscreteTopology (p ⁻¹' {x}) := (hp x).discreteTopology_fiber
  exact countable_of_Lindelof_of_discrete

end IsCoveringMap

