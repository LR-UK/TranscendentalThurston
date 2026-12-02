module

public import Thurston.Topology.RiemannPuncturesConnected
public import Thurston.Teichmuller.PullbackMap

@[expose] public section

/-! # The regular components used by the islands argument -/

open Set Filter Topology SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : LocalMap S} {A : Set S}

/-- Removing the isolated preimages of the marks keeps each domain
component connected. -/
theorem connectedComponentIn_regDomain_eq
    (hf : Continuous f.map) (hA : IsClosed A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A) {x₀ : S} (hx₀ : x₀ ∈ regDomain f A) :
    connectedComponentIn (regDomain f A) x₀ =
      connectedComponentIn (f.source : Set S) x₀ ∩ regDomain f A := by
  letI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  let U := connectedComponentIn (f.source : Set S) x₀
  have hUo : IsOpen U := f.source.isOpen.connectedComponentIn
  let V : TopologicalSpace.Opens S := ⟨U, hUo⟩
  have hUV : U ⊆ (f.source : Set S) := connectedComponentIn_subset _ _
  have hUconn : IsPreconnected U := isPreconnected_connectedComponentIn
  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hUconn
  let R : Set V := Subtype.val ⁻¹' regDomain f A
  have hRo : IsOpen R := (isOpen_regDomain hf hA).preimage continuous_subtype_val
  have hRi (x : V) (hx : x ∉ R) : ∀ᶠ y in 𝓝[≠] x, y ∈ R := by
    have hsrc : (x : S) ∈ (f.source : Set S) := hUV x.2
    have hxa : f.totalize (x : S) ∈ A := by
      by_contra h
      exact hx ⟨hsrc, h⟩
    have ht : Tendsto (Subtype.val : V → S) (𝓝[≠] x) (𝓝[≠] (x : S)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hy
      exact fun h => hy (mem_singleton_iff.2 (Subtype.val_injective h))
    exact ht.eventually (hiso _ hsrc hxa)
  have hR := isPreconnected_of_open_compl_isolated hRo hRi
  have hEq : (Subtype.val : V → S) '' R = U ∩ regDomain f A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hUreg : IsPreconnected (U ∩ regDomain f A) := by
    rw [← hEq]
    exact hR.image Subtype.val continuous_subtype_val.continuousOn
  apply subset_antisymm
  · intro x hx
    exact ⟨connectedComponentIn_mono x₀ (inter_subset_left :
      regDomain f A ⊆ (f.source : Set S)) hx, connectedComponentIn_subset _ _ hx⟩
  · exact hUreg.subset_connectedComponentIn
      ⟨mem_connectedComponentIn hx₀.1, hx₀⟩ inter_subset_right

/-- The infinite fibres supplied by the finite-type islands property on
the domain components lie in the corresponding regular components. -/
theorem infinite_fibre_in_regular_component_of_islands
    (hf : Continuous f.map) (hA : IsClosed A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ A,
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    {x₀ y : S} (hx₀ : x₀ ∈ regDomain f A) (hy : y ∉ A) :
    {x | x ∈ connectedComponentIn (regDomain f A) x₀ ∧ f.totalize x = y}.Infinite := by
  rw [connectedComponentIn_regDomain_eq hf hA hiso hx₀]
  apply (hIslands x₀ hx₀.1 y hy).mono
  rintro x ⟨hx, hxy⟩
  exact ⟨⟨hx, connectedComponentIn_subset _ _ hx, fun h => hy (hxy ▸ h)⟩, hxy⟩

/-- A nonempty domain has a regular point when preimages of the marks
are isolated. -/
theorem regDomain_nonempty_of_nonempty_source
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (hW : (f.source : Set S).Nonempty) :
    (regDomain f A).Nonempty := by
  obtain ⟨x, hx⟩ := hW
  by_cases hxA : f.totalize x ∈ A
  · obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hiso x hx hxA)
    obtain ⟨B, -, -, hB, hpc⟩ := exists_open_nhd_punctured_isPathConnected hU
    obtain ⟨y, hy⟩ := hpc.nonempty
    exact ⟨y, hsub ⟨hB hy.1, hy.2⟩⟩
  · exact ⟨x, hx, hxA⟩

/-- A nonempty finite-type domain supplies the infinite regular fibre
needed in the pullback dichotomy, once the islands input is instantiated. -/
theorem exists_infinite_fibre_in_regular_component_of_islands
    (hf : Continuous f.map) (hA : IsClosed A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ A,
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hW : (f.source : Set S).Nonempty) :
    ∃ x₀ y : S, y ∉ A ∧
      {x | x ∈ connectedComponentIn (regDomain f A) x₀ ∧ f.totalize x = y}.Infinite := by
  obtain ⟨x₀, hx₀⟩ := regDomain_nonempty_of_nonempty_source hiso hW
  exact ⟨x₀, f.totalize x₀, hx₀.2,
    infinite_fibre_in_regular_component_of_islands hf hA hiso hIslands hx₀ hx₀.2⟩

end Thurston
