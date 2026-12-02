module

public import Thurston.PartialMap.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

/-! # Marked fibres of a discrete partial map -/

open Set Filter Topology

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S]

/-- Ambient fibre discreteness gives countability over a countable set
of marked values in a second-countable surface. -/
theorem countable_marked_fibres_of_eventually_ne [SecondCountableTopology S]
    (f : LocalMap S)
    (h : ∀ x ∈ (f.source : Set S), ∀ᶠ y in 𝓝[≠] x, f.totalize y ≠ f.totalize x)
    {A : Set S} (hA : A.Countable) :
    ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable := by
  have hF (a : S) : IsDiscrete ((f.source : Set S) ∩ f.totalize ⁻¹' {a}) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    have hEv : ∀ᶠ y in 𝓝 x, y ∈ ({x}ᶜ : Set S) → f.totalize y ≠ f.totalize x :=
      eventually_nhdsWithin_iff.1 (h x hx.1)
    obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 hEv
    refine ⟨U, hUo, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyF⟩
      by_contra hn
      have he : f.totalize y = f.totalize x := hyF.2.trans hx.2.symm
      exact hU hy hn he
    · rintro rfl
      exact ⟨hxU, hx⟩
  have he : (f.source : Set S) ∩ f.totalize ⁻¹' A =
      ⋃ a ∈ A, (f.source : Set S) ∩ f.totalize ⁻¹' {a} := by
    ext x
    simp
  rw [he]
  exact hA.biUnion fun a _ => (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (hF a)

end SurfaceDynamics.LocalMap
