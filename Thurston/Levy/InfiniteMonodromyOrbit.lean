module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # A finite orbit cannot exhaust the monodromy of a connected infinite cover -/

open Set Function

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
  {p : E → X} {x : X}

/-- Monodromy on the fibre of a path-connected covering is transitive. -/
theorem exists_monodromyPerm_eq (cov : IsCoveringMap p) (e e' : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x, cov.monodromyPerm x γ e = e' := by
  let P := PathConnectedSpace.somePath (e : E) (e' : E)
  let Q : Path.Homotopic.Quotient (e : E) (e' : E) := .mk P
  let f : C(E, X) := ⟨p, cov.continuous⟩
  have he : p e = x := e.2
  have he' : p e' = x := e'.2
  let γ := (Q.map f).cast he.symm he'.symm
  refine ⟨.fromPath γ, ?_⟩
  change cov.monodromy γ e = e'
  apply cov.monodromy_eq_of_map_eq Q
  change Q.map f = γ.cast he he'
  simp [γ]

/-- A subgroup of loops mapping onto the full fundamental group has an infinite
monodromy orbit in a path-connected cover with infinite fibre. -/
theorem infinite_range_monodromyPerm_of_surjective (cov : IsCoveringMap p)
    [Infinite (p ⁻¹' {x})] (e : p ⁻¹' {x}) {G : Type*} {a : G → FundamentalGroup X x}
    (ha : Surjective a) :
    (range fun g => cov.monodromyPerm x (a g) e).Infinite := by
  have hu : (range fun g => cov.monodromyPerm x (a g) e) = univ := by
    apply eq_univ_of_forall
    intro e'
    obtain ⟨γ, hγ⟩ := cov.exists_monodromyPerm_eq e e'
    obtain ⟨g, rfl⟩ := ha γ
    exact ⟨g, hγ⟩
  rw [hu]
  exact Set.infinite_univ

end IsCoveringMap

