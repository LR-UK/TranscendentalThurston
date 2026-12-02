module

public import Thurston.Levy.HolomorphicCollarComplement

@[expose] public section

/-! # The side of an analytic collar belonging to a complementary component -/

open Set Metric Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- On an annular subcollar, the portion on the complementary component
side is exactly the concentric subannulus below the boundary radius. -/
theorem HolomorphicCapBoundary.image_annulus_inter_connectedComponentIn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {A : Finset X} {K : Set X}
    {γ : C(Circle, puncturedOpens A)} (C : HolomorphicCapBoundary (K := K) γ)
    (hK : range (fun t => (γ t : X)) ⊆ K) {x : X}
    (hB : range (fun t => (γ t : X)) ⊆ frontier (connectedComponentIn Kᶜ x))
    {a b : ℝ} (ha : 0 < a) (har : a < C.radius) (hrb : C.radius < b)
    (hdom : annulus a b ⊆ C.dom) :
    (fun z => (C.chart z : X)) '' annulus a b ∩ connectedComponentIn Kᶜ x =
      (fun z => (C.chart z : X)) '' annulus a C.radius := by
  let f : ℂ → X := fun z => (C.chart z : X)
  let B := connectedComponentIn Kᶜ x
  let D : ConfAnnulus (puncturedOpens A) := ⟨a, b, ha, har.trans hrb, C.chart,
    C.injective.mono hdom, fun z hz => C.holomorphic z (hdom hz)⟩
  have hBound : range (fun t => (γ t : X)) = f '' sphere 0 C.radius := by
    rw [← range_complex_mul_circle C.radius_pos, ← Set.range_comp]
    apply congrArg (range : (Circle → X) → Set X)
    funext z
    exact congrArg Subtype.val (C.boundary z)
  have hSub : annulus a C.radius ⊆ annulus a b := annulus_subset_annulus le_rfl hrb.le
  have hDir : f '' annulus a b ∩ B ⊆ f '' annulus a C.radius := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
    refine mem_image_of_mem _ ⟨hz.1, lt_of_not_ge fun he => ?_⟩
    rcases he.eq_or_lt with he | he
    · have hEq : f z ∈ f '' sphere 0 C.radius :=
        mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 he.symm)
      exact connectedComponentIn_subset Kᶜ x hzB (hK (hBound.symm.subset hEq))
    · exact connectedComponentIn_subset Kᶜ x hzB (interior_subset (C.inside _ (hdom hz) he))
  refine Subset.antisymm hDir fun y hy => ⟨image_mono hSub hy, ?_⟩
  have hOpen : IsOpen (f '' annulus a b) := D.isOpen_intoSurface_image (isOpen_annulus _ _) Subset.rfl
  let t : Circle := 1
  have ht : C.radius < b := hrb
  have htU : (γ t : X) ∈ f '' annulus a b := by
    have hS : (γ t : X) ∈ f '' sphere 0 C.radius := hBound.subset (mem_range_self t)
    apply image_mono _ hS
    intro z hz
    have hz' := mem_sphere_zero_iff_norm.1 hz
    exact ⟨hz' ▸ har, hz' ▸ ht⟩
  obtain ⟨y₀, hy₀, hyB⟩ := mem_closure_iff_nhds.1
    (frontier_subset_closure (hB (mem_range_self t))) _ (hOpen.mem_nhds htU)
  have hAnn := ((isPathConnected_round_annulus ha har).image'
    (D.continuousOn_intoSurface.mono hSub)).isConnected.isPreconnected
  have hOut : f '' annulus a C.radius ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.outside z (hdom (hSub hz)) hz.2
  have hSmall := hAnn.subset_connectedComponentIn (hDir ⟨hy₀, hyB⟩) hOut hy
  rwa [← connectedComponentIn_eq hyB] at hSmall

end Thurston
