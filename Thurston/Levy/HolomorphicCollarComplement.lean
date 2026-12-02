module

public import Thurston.Levy.AnnularBorderedCore
public import Thurston.Topology.AnnulusNearCore
public import Thurston.Topology.AnnulusSides
public import TauCeti.Topology.ConnectedComponents

@[expose] public section

/-! # The complementary components determined by holomorphic collars -/

open Set Metric Filter Function Topology LiZhongQC TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {A : Finset X} {K : Set X}
    {γ : C(Circle, puncturedOpens A)}

/-- The exterior part of the collar is an open connected annulus, and
every point of the boundary is in its closure. -/
theorem HolomorphicCapBoundary.exists_connected_exterior
    (C : HolomorphicCapBoundary (K := K) γ)
    (hK : range (fun t => (γ t : X)) ⊆ K) :
    ∃ U : Set X, IsOpen U ∧ range (fun t => (γ t : X)) ⊆ U ∧
      (U \ K).Nonempty ∧ IsPreconnected (U \ K) ∧
      range (fun t => (γ t : X)) ⊆ closure (U \ K) := by
  let r := C.radius
  have hr : 0 < r := C.radius_pos
  have hS : sphere (0 : ℂ) r ⊆ C.dom := by
    rw [← range_complex_mul_circle hr]
    exact range_subset_iff.2 C.circle_mem
  obtain ⟨a, b, ha, har, hrb, hab⟩ :=
    exists_round_annulus_subset_open_of_sphere_subset C.open_dom hr hS
  let B : ConfAnnulus (puncturedOpens A) :=
    ⟨a, b, ha, har.trans hrb, C.chart, C.injective.mono hab, fun z hz => C.holomorphic z (hab hz)⟩
  let U : Set X := B.intoSurface '' annulus a b
  let V : Set X := B.intoSurface '' annulus a r
  have hUS : sphere (0 : ℂ) r ⊆ annulus a b := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ har, hz ▸ hrb⟩
  have hBound : range (fun t => (γ t : X)) = B.intoSurface '' sphere 0 r := by
    rw [← range_complex_mul_circle hr, ← Set.range_comp]
    apply congrArg (range : (Circle → X) → Set X)
    funext z
    exact congrArg Subtype.val (C.boundary z)
  have hKU : U \ K = V := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzK⟩
      refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
      rcases lt_trichotomy ‖z‖ r with h | h | h
      · exact h
      · exact (hzK (hK (hBound.symm.subset
          (mem_image_of_mem B.intoSurface (mem_sphere_zero_iff_norm.2 h))))).elim
      · exact (hzK (interior_subset (C.inside _ (hab hz) h))).elim
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ annulus a b := ⟨hz.1, hz.2.trans hrb⟩
      exact ⟨mem_image_of_mem B.intoSurface hz', C.outside _ (hab hz') hz.2⟩
  have hVdom : annulus a r ⊆ annulus a b := annulus_subset_annulus le_rfl hrb.le
  have hVcon : IsPreconnected V :=
    ((isPathConnected_round_annulus ha har).image'
      (B.continuousOn_intoSurface.mono hVdom)).isConnected.isPreconnected
  have hVne : V.Nonempty := ((isPathConnected_round_annulus ha har).nonempty).image _
  obtain ⟨c, hac, hcr⟩ := exists_between har
  have hcd : {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ r} ⊆ B.dom :=
    fun _ hz => ⟨hac.trans_le hz.1, hz.2.trans_lt hrb⟩
  obtain ⟨-, hInside, hClosure, -⟩ := embedded_round_band_geometry (ha.trans hac) hcr
    (B.continuousOn_intoSurface.mono hcd) (B.injOn_intoSurface.mono hcd)
  have hClo : B.intoSurface '' sphere 0 r ⊆ closure V := by
    rintro _ ⟨z, hz, rfl⟩
    have hn := mem_sphere_zero_iff_norm.1 hz
    have hMem : B.intoSurface z ∈ B.intoSurface '' {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ r} :=
      mem_image_of_mem _ ⟨hn ▸ hcr.le, hn ▸ le_rfl⟩
    rw [hClosure, hInside] at hMem
    exact closure_mono (image_mono (annulus_subset_annulus hac.le le_rfl)) hMem
  exact ⟨U, B.isOpen_intoSurface_image (isOpen_annulus _ _) subset_rfl,
    hBound.subset.trans (image_mono hUS), hKU.symm ▸ hVne, hKU.symm ▸ hVcon,
    hKU.symm ▸ hBound.subset.trans hClo⟩

/-- A collared boundary circle belongs to precisely one complementary
component. If the frontier of another component meets the circle,
then the two components are equal. -/
theorem HolomorphicCapBoundary.exists_complementary_component
    (C : HolomorphicCapBoundary (K := K) γ)
    (hK : range (fun t => (γ t : X)) ⊆ K) :
    ∃ x ∈ Kᶜ, range (fun t => (γ t : X)) ⊆ frontier (connectedComponentIn Kᶜ x) ∧
      ∀ y, (range (fun t => (γ t : X)) ∩ frontier (connectedComponentIn Kᶜ y)).Nonempty →
        connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ x := by
  obtain ⟨U, hU, hBound, ⟨x, hx⟩, hCon, hClo⟩ := C.exists_connected_exterior hK
  have hVB : U \ K ⊆ connectedComponentIn Kᶜ x :=
    hCon.subset_connectedComponentIn hx (fun _ hz => hz.2)
  refine ⟨x, hx.2, ?_, ?_⟩
  · intro y hy
    exact ⟨closure_mono hVB (hClo hy),
      fun hi => connectedComponentIn_subset Kᶜ x (interior_subset hi) (hK hy)⟩
  · rintro y ⟨p, hp, hFront⟩
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hFront)
      U (hU.mem_nhds (hBound hp))
    have hz' := hVB ⟨hzU, connectedComponentIn_subset Kᶜ y hz⟩
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- The frontier of each complementary component is exactly the union of
the original analytic circles that bound that component. -/
theorem CollaredBorderedCore.frontier_connectedComponentIn_compl_eq_biUnion
    {I : Type*} (C : CollaredBorderedCore (I := I) A K)
    (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i)) (x : X) :
    frontier (connectedComponentIn Kᶜ x) =
      ⋃ i : {i : I // range (fun t => (C.boundary i t : X)) ⊆ frontier (connectedComponentIn Kᶜ x)},
        range (fun t => (C.boundary i t : X)) := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let R (i : I) := range (fun t => (C.boundary i t : X))
  have hR (i : I) : R i ⊆ K := by
    calc
      _ ⊆ ⋃ j, R j := subset_iUnion R i
      _ = frontier K := C.frontier_eq.symm
      _ ⊆ K := frontier_subset_closure.trans C.closed.closure_eq.subset
  have hFront : frontier (connectedComponentIn Kᶜ x) ⊆ frontier K := by
    intro y hy
    have hyK := TauCeti.frontier_connectedComponentIn_subset_compl C.closed.isOpen_compl x hy
    have hyC := closure_mono (connectedComponentIn_subset Kᶜ x) (frontier_subset_closure hy)
    rw [closure_compl] at hyC
    change y ∈ closure K \ interior K
    exact ⟨subset_closure (by simpa only [compl_compl] using hyK), hyC⟩
  apply Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (C.frontier_eq ▸ hFront hz)
    obtain ⟨y, -, hBi, hUnique⟩ := (P i).exists_complementary_component (hR i)
    have hEq : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y :=
      hUnique x ⟨z, hi, hz⟩
    have hSub : R i ⊆ frontier (connectedComponentIn Kᶜ x) := by rwa [hEq]
    exact mem_iUnion.2 ⟨⟨i, hSub⟩, hi⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact i.2 hi

end Thurston
