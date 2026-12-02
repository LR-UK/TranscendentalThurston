module

public import Thurston.Teichmuller.FiniteCoverRemovableEnd
public import Thurston.Teichmuller.FiniteTypeRegularCover
public import Thurston.Teichmuller.FiniteTypeIslands
public import Jacobians.MappingDegree.PathConnectedComplFinite
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import TauCeti.Geometry.Manifold.ChartedSpace

@[expose] public section

/-! # Infinite degree on every component of a proper finite-type map -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

universe u

/-- If a connected regular component has finite degree, filling its
boundary makes its image in the connected ambient source dense.
Consequently a proper original domain would have a removable puncture. -/
theorem infinite_fibres_of_finiteType_cover
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [CompactSpace S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hProper : (f.source : Set S) ≠ univ)
    (hRem : HasNoIsolatedRemovableSingularities f.source f.totalize)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hIso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite := by
  let e := m.marking
  let W := e '' (f.source : Set S)
  let g := f.totalize ∘ e.symm
  let : T2Space m.carrier := e.t2Space
  let : CompactSpace m.carrier := e.compactSpace
  let : ConnectedSpace m.carrier := e.surjective.connectedSpace e.continuous
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ _
  let : PerfectSpace S := ChartedSpace.perfectSpace (H := ℂ)
  intro x₀ hx₀ y hy
  let C := connectedComponentIn (f.source : Set S) x₀
  let V := regDomain f (A : Set S)
  have hCo : IsOpen C := f.source.isOpen.connectedComponentIn
  have hPick : ∃ a, a ∈ V ∧ a ∈ C := by
    by_cases hxA : f.totalize x₀ ∈ (A : Set S)
    · have hCev : ∀ᶠ x in 𝓝[≠] x₀, x ∈ C :=
        nhdsWithin_le_nhds (hCo.mem_nhds (mem_connectedComponentIn hx₀))
      exact ((hIso x₀ hx₀ hxA).and hCev).exists
    · exact ⟨x₀, ⟨hx₀, hxA⟩, mem_connectedComponentIn hx₀⟩
  obtain ⟨a, ha, haC⟩ := hPick
  obtain ⟨U, p, hU, hPath, hp, hRead⟩ := exists_holomorphic_regular_cover_at hf hSing ha m
  have hComp : connectedComponentIn V a ⊆ C := by
    have hEq : connectedComponentIn (f.source : Set S) a = C := (connectedComponentIn_eq haC).symm
    rw [← hEq]
    exact connectedComponentIn_mono a inter_subset_left
  have hSrcU : (U : Set m.carrier) ⊆ W := by
    rw [hU]
    exact image_mono ((connectedComponentIn_subset V a).trans inter_subset_left)
  have hRead' (z : U) : (p z : S) = g z := hRead z
  have hHol (z : m.carrier) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := by
    exact (hm.1 z (hSrcU hz)).mdifferentiableAt
      ((e.isOpenMap _ f.source.isOpen).mem_nhds (hSrcU hz))
  intro hFinite
  let y₀ : puncturedOpens A := ⟨y, hy⟩
  have hFinP : Finite (p ⁻¹' {y₀}) := by
    let : Finite {x | x ∈ C ∧ f.totalize x = y} := hFinite.to_subtype
    have hImage (z : p ⁻¹' {y₀}) : e.symm (z : U) ∈ {x | x ∈ C ∧ f.totalize x = y} := by
      have hZu : ((z : U) : m.carrier) ∈ e '' connectedComponentIn V a := by
        rw [← hU]
        exact (z : U).2
      obtain ⟨w, hw, he⟩ := hZu
      have hWP : p (z : U) = y₀ := z.2
      refine ⟨hComp ?_, (hRead (z : U)).symm.trans (congrArg Subtype.val hWP)⟩
      rw [← he, e.symm_apply_apply]
      exact hw
    apply Finite.of_injective (fun z : p ⁻¹' {y₀} => (⟨e.symm (z : U), hImage z⟩ :
      {x | x ∈ C ∧ f.totalize x = y}))
    intro z z' h
    apply Subtype.ext
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val h)
  have hYPath : IsPathConnected ((A : Set S)ᶜ) :=
    Jacobians.Discharge.Manifold.isPathConnected_compl_finite_of_connected_chartedSpace_complex
      A.finite_toSet ⟨y, hy⟩
  let : PathConnectedSpace (puncturedOpens A) :=
    isPathConnected_iff_pathConnectedSpace.1 hYPath
  have hAllFin (z : puncturedOpens A) : (p ⁻¹' {z}).Finite := by
    let : Finite (p ⁻¹' {y₀}) := hFinP
    let : Finite (p ⁻¹' {z}) := Finite.of_equiv _
      (coveringFiberEquiv hp (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ z)))
    exact Set.toFinite _
  have hClO : IsOpen (closure (U : Set m.carrier)) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases hzu : z ∈ (U : Set m.carrier)
    · exact Filter.mem_of_superset (U.isOpen.mem_nhds hzu) subset_closure
    · have hN := (finite_cover_boundary_is_removable hp hAllFin hRead' hHol hz hzu).1
      exact Filter.mem_of_superset (insert_mem_nhds_iff.2 hN)
        (insert_subset_iff.2 ⟨hz, subset_closure⟩)
  have hClAll : closure (U : Set m.carrier) = univ :=
    (show IsClopen (closure (U : Set m.carrier)) from ⟨isClosed_closure, hClO⟩).eq_univ
      (hPath.nonempty.mono subset_closure)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (f.source : Set S) := by
    by_contra! h
    exact hProper (eq_univ_iff_forall.2 h)
  have hxW : e x ∉ W := fun h => hx (e.injective.mem_set_image.1 h)
  have hxCl : e x ∈ closure (U : Set m.carrier) := hClAll.symm ▸ mem_univ _
  obtain ⟨hNU, q, -, hLim⟩ :=
    finite_cover_boundary_is_removable hp hAllFin hRead' hHol hxCl (fun h => hxW (hSrcU h))
  exact (hRem.comp_homeomorph e) (e x)
    ⟨closure_mono hSrcU hxCl, fun h => hxW (interior_subset h)⟩
    (Filter.mem_of_superset hNU hSrcU) q hLim

end Thurston

