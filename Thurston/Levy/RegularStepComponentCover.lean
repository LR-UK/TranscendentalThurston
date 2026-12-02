module

public import Thurston.Teichmuller.RegularComponents
public import Thurston.Topology.ConnectedCoverComponents
public import Thurston.Levy.MarkedPuncturedRegularIterate

@[expose] public section

/-! # The infinite original one-step cover over the marked target -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Every component of the original one-step regular covering has
infinite fibres under the finite-type islands hypothesis, also when
the target is written in any of the ray markings. -/
theorem regular_step_component_cover_of_islands
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} (m : MarkedStructure S)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (a : f.regularIterateDomain (A : Set S) 1) :
    let E := connectedComponent a
    let p (z : E) := m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 z)
    PathConnectedSpace E ∧ IsCoveringMap p ∧ ∀ y, (p ⁻¹' {y}).Infinite := by
  intro E p
  have hEq : f.regularIterateDomain (A : Set S) 1 = regDomain f (A : Set S) := by
    ext x
    simp [LocalMap.regularIterateDomain, LocalMap.iterateDomain_one, regDomain]
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hReg : IsOpen (f.regularIterateDomain (A : Set S) 1) := hEq ▸ isOpen_regDomain hf A.finite_toSet.isClosed
  let : LocallyPathConnectedSpace (f.regularIterateDomain (A : Set S) 1) := hReg.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (((A : Set S)ᶜ) : Set S) :=
    A.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace
  have hE : PathConnectedSpace E := by
    change PathConnectedSpace (connectedComponent a)
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have hCover := isCoveringMap_connectedComponent
    (f.isCoveringMap_regularIterateMap A.finite_toSet hf hs hA 1) a
  refine ⟨hE, hCover.homeomorph_comp (m.puncturedMarking A), ?_⟩
  intro y
  let y₀ := (m.puncturedMarking A).symm y
  have ha : (a : S) ∈ regDomain f (A : Set S) := hEq ▸ a.2
  have hInf := infinite_fibre_in_regular_component_of_islands hf A.finite_toSet.isClosed hiso hIslands ha y₀.2
  have hSub : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) (a : S) ∧ f.totalize x = (y₀ : S)} ⊆
      (fun z : E => ((z : f.regularIterateDomain (A : Set S) 1) : S)) '' (p ⁻¹' {y}) := by
    rintro x ⟨hx, hy⟩
    rw [← hEq, connectedComponentIn_eq_image a.2] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 z) = y
    rw [← (m.puncturedMarking A).apply_symm_apply y]
    apply congrArg (m.puncturedMarking A)
    apply Subtype.ext
    simpa [LocalMap.regularIterateMap] using hy
  exact (hInf.mono hSub).of_image

end Thurston
