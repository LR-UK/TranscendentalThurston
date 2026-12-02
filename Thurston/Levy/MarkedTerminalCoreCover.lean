module

public import Thurston.Levy.FiniteCoverOfPlacedInterior
public import Thurston.Levy.RegularStepComponentCover

@[expose] public section

/-! # The placed finite cover inside the original regular component -/

open Set Function Topology LiZhongQC SurfaceDynamics
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- A placed compact part of the upper limit supplies a finite cover
of the interior of the lower placed core. Its source maps into one
component of the original regular covering, which has infinite fibres
by the islands hypothesis. -/
theorem exists_marked_terminal_core_cover
    {S B Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace Y]
    {f : LocalMap S} {A : Finset S} (m : MarkedStructure S)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    {K L : Set B} (hKL : K ⊆ interior L) (J : C(L, m.carrier)) (hJ : Injective J)
    (hP : ∀ x : L, J x ∉ m.markImage A)
    {p : Y → B} (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
    {U : Set Y} (hU : IsPathConnected U) (hSub : p ⁻¹' interior K ⊆ U)
    (I : C(U, f.regularIterateDomain (A : Set S) 1))
    (hI : ∀ z : (p ⁻¹' interior K),
      (m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 (I ⟨z, hSub z.2⟩)) : m.carrier) =
        J ⟨p z, interior_subset (hKL (interior_subset z.2))⟩) :
    let C := J '' ((Subtype.val : L → B) ⁻¹' K)
    let V := (Subtype.val : ((m.markImage A : Set m.carrier)ᶜ : Set m.carrier) → m.carrier) ⁻¹' interior C
    ∃ a : f.regularIterateDomain (A : Set S) 1,
      let E := connectedComponent a
      let q (z : E) := m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 z)
      PathConnectedSpace E ∧ IsCoveringMap q ∧ (∀ y, (q ⁻¹' {y}).Infinite) ∧
      ∃ (p' : (p ⁻¹' interior K) → V) (F : C(p ⁻¹' interior K, E)),
        IsCoveringMap p' ∧ (∀ y, (p' ⁻¹' {y}).Finite) ∧ q ∘ F = Subtype.val ∘ p' := by
  intro C V
  let : T2Space m.carrier := m.marking.t2Space
  obtain ⟨u, hu⟩ := hU.nonempty
  let a := I ⟨u, hu⟩
  let E := connectedComponent a
  let q (z : E) := m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 z)
  have hPath : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hU
  have hImage : IsPreconnected (range I) := isPreconnected_range I.continuous
  have hMem (z : U) : I z ∈ E :=
    hImage.subset_connectedComponent (mem_range_self ⟨u, hu⟩) (mem_range_self z)
  let F : C(p ⁻¹' interior K, E) :=
    ⟨fun z => ⟨I ⟨z, hSub z.2⟩, hMem _⟩,
      (I.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  obtain ⟨hE, hq, hI'⟩ := regular_step_component_cover_of_islands m hf hs hA hiso hIslands a
  obtain ⟨p', hCover, hFin', hComm⟩ := exists_finite_cover_over_placed_core_interior hKL J hJ
    (P := (m.markImage A : Set m.carrier)) hP hp hFin (q := q) F hI
  exact ⟨a, hE, hq, hI', p', F, hCover, hFin', hComm⟩

end Thurston
