module

public import Thurston.Obstruction.SmallMarkedSphereCover
public import Thurston.Teichmuller.RegularComponents
public import Thurston.Topology.ConnectedCoverComponents
public import Thurston.Topology.SerialBridge

@[expose] public section

/-! # The regular covering in holomorphic pullback coordinates -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

universe u

/-- Straightening carries the chosen regular component and its covering
to the actual marked source coordinate. -/
theorem exists_holomorphic_regular_cover_at
    {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} (hf : Continuous f.map)
    (hSing : f.singularValues ⊆ (A : Set S)) {x : S} (hx : x ∈ regDomain f (A : Set S))
    (m : MarkedStructure S) :
    ∃ (U : TopologicalSpace.Opens m.carrier) (p : U → puncturedOpens A),
      (U : Set m.carrier) = m.marking '' connectedComponentIn (regDomain f (A : Set S)) x ∧
      IsPathConnected (U : Set m.carrier) ∧ IsCoveringMap p ∧
      ∀ z, (p z : S) = f.totalize (m.marking.symm z) := by
  let e := m.marking
  let V := regDomain f (A : Set S)
  let a : V := ⟨x, hx⟩
  let R := connectedComponentIn V x
  let E := connectedComponent a
  have hV : IsOpen V := isOpen_regDomain hf A.finite_toSet.isClosed
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ _
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ _
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let : LocallyConnectedSpace V := inferInstance
  let : LocallyPathConnectedSpace (puncturedOpens A) :=
    (puncturedOpens A).isOpen.locallyPathConnectedSpace
  let : LocallyConnectedSpace (puncturedOpens A) := inferInstance
  have hR : IsOpen R := hV.connectedComponentIn
  have hre : R = (Subtype.val : V → S) '' E := connectedComponentIn_eq_image hx
  let U : TopologicalSpace.Opens m.carrier := ⟨e '' R, e.isOpenMap _ hR⟩
  have hDomU (z : U) : e.symm z ∈ R := by
    obtain ⟨w, hw, he⟩ := z.2
    rw [← he, e.symm_apply_apply]
    exact hw
  let j₀ (z : U) : V := ⟨e.symm z, connectedComponentIn_subset V x (hDomU z)⟩
  have hj₀ (z : U) : j₀ z ∈ E := by
    obtain ⟨w, hw, he⟩ := (show e.symm z ∈ (Subtype.val : V → S) '' E from hre ▸ hDomU z)
    exact (Subtype.ext he : w = j₀ z) ▸ hw
  let j : U ≃ₜ E :=
    { toFun z := ⟨j₀ z, hj₀ z⟩
      invFun w := ⟨e ((w : V) : S), mem_image_of_mem _ (hre.symm ▸ ⟨w, w.2, rfl⟩)⟩
      left_inv z := Subtype.ext (e.apply_symm_apply z)
      right_inv w := Subtype.ext (Subtype.ext (e.symm_apply_apply (w : V)))
      continuous_toFun := ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (e.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  let P (z : V) : puncturedOpens A := ⟨f.totalize z, z.2.2⟩
  let p (z : U) : puncturedOpens A := P (j z)
  have hCov : IsCoveringMap P := isCoveringMap_regularDomain_endpoint f hSing
  have hp : IsCoveringMap p := (isCoveringMap_connectedComponent hCov a).comp_homeomorph j
  have hPath : IsPathConnected (U : Set m.carrier) := by
    rw [show (U : Set m.carrier) = e '' R from rfl, hre]
    change IsPathConnected (e '' (Subtype.val '' connectedComponent a))
    rw [← pathComponent_eq_connectedComponent]
    exact (isPathConnected_pathComponent.image continuous_subtype_val).image e.continuous
  exact ⟨U, p, rfl, hPath, hp, fun _ => rfl⟩

/-- Straightening the source preserves the connected regular covering,
its infinite fibres, and its avoidance of every marked source point. -/
theorem exists_holomorphic_regular_component
    {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hSing : f.singularValues ⊆ (A : Set S))
    (hFor : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hIso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hI : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hDom : (f.source : Set S).Nonempty)
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    ∃ (U : TopologicalSpace.Opens m.carrier) (p : U → puncturedOpens A),
      (U : Set m.carrier) ⊆ m.marking '' (f.source : Set S) ∧
      Disjoint (U : Set m.carrier) (m.marking '' (A : Set S)) ∧
      IsPathConnected (U : Set m.carrier) ∧ IsCoveringMap p ∧
      (∀ z, (p z : S) = f.totalize (m.marking.symm z)) ∧ ∀ y, (p ⁻¹' {y}).Infinite := by
  obtain ⟨x, hx⟩ := regDomain_nonempty_of_nonempty_source hIso hDom
  obtain ⟨U, p, hU, hPath, hp, hRead⟩ := exists_holomorphic_regular_cover_at hf hSing hx m
  let e := m.marking
  let V := regDomain f (A : Set S)
  let R := connectedComponentIn V x
  have hSub : (U : Set m.carrier) ⊆ e '' (f.source : Set S) := by
    rw [hU]
    exact image_mono ((connectedComponentIn_subset V x).trans inter_subset_left)
  have hDisjoint : Disjoint (U : Set m.carrier) (e '' (A : Set S)) := by
    rw [hU, Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, he⟩
    have hwV : w ∈ V := connectedComponentIn_subset V x hw
    have hwA : w ∈ (A : Set S) := e.injective he ▸ hz
    exact hwV.2 ((f.totalize_eq hwV.1).symm ▸ hFor ⟨w, hwV.1⟩ hwA)
  refine ⟨U, p, hSub, hDisjoint, hPath, hp, hRead, ?_⟩
  intro y
  have hInf := infinite_fibre_in_regular_component_of_islands hf A.finite_toSet.isClosed hIso hI hx y.2
  apply Set.Infinite.of_image (f := (Subtype.val : U → m.carrier))
  apply (hInf.image e.injective.injOn).mono
  rintro _ ⟨w, ⟨hw, hy⟩, rfl⟩
  let z : U := ⟨e w, by
    change e w ∈ (U : Set m.carrier)
    rw [hU]
    exact mem_image_of_mem e hw⟩
  refine ⟨z, ?_, rfl⟩
  apply Subtype.ext
  rw [hRead]
  change f.totalize (e.symm (e w)) = (y : S)
  rwa [e.symm_apply_apply]

end Thurston