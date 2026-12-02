module

public import Thurston.Levy.AnnularCollarCapping
public import Thurston.Levy.FiniteHolomorphicCollars
public import Thurston.Levy.ComplementaryCollarSide

@[expose] public section

/-! # Analytic collars of a fixed complementary region -/

open Set Metric Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The indices of the original circles that bound the given complementary
component. -/
def ComplementaryBoundaryIndex
    {I X : Type*} [TopologicalSpace X] [T2Space X] {A : Finset X} {K : Set X}
    (C : CollaredBorderedCore (I := I) A K) (x : X) :=
  {i : I // range (fun z => (C.boundary i z : X)) ⊆ frontier (connectedComponentIn Kᶜ x)}

theorem CollaredBorderedCore.exists_annular_capping_collars
    {I X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [Finite I] {A : Finset X} {K : Set X}
    (C : CollaredBorderedCore (I := I) A K)
    (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i)) (x : X) :
    let B := connectedComponentIn Kᶜ x
    let J := ComplementaryBoundaryIndex C x
    ∃ C' : J → AnnularCappingCollar B,
      (∀ j, (C' j).mid = (P j.1).radius ∧ (C' j).chart = fun z => ((P j.1).chart z : X)) ∧
      (∀ j, (C' j).shell ⊆ (P j.1).dom) ∧
      (frontier B ⊆ ⋃ j, (C' j).image) ∧
      (Pairwise fun i j => Disjoint ((C' i).chart '' (C' i).shell)
        ((C' j).chart '' (C' j).shell)) ∧
      (∀ j z, z ∈ annulus (C' j).low (C' j).high →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C' j).chart z) := by
  classical
  let B := connectedComponentIn Kᶜ x
  let J := ComplementaryBoundaryIndex C x
  obtain ⟨W, a, b, hSep, hData⟩ := C.exists_disjoint_holomorphic_collars P
  let f (i : I) (z : ℂ) : X := (P i).chart z
  have hopenA (i : I) : annulus (a i) (b i) ⊆ (P i).dom :=
    fun _ hz => (hData i).2.2.2.2.1 ⟨hz.1.le, hz.2.le⟩
  let N (i : I) : ConfAnnulus (puncturedOpens A) :=
    ⟨a i, b i, (hData i).2.1, (hData i).2.2.1.trans (hData i).2.2.2.1, (P i).chart,
      (P i).injective.mono (hopenA i), fun z hz => (P i).holomorphic z (hopenA i hz)⟩
  have hK (i : I) : range (fun z => (C.boundary i z : X)) ⊆ K := by
    calc
      _ ⊆ ⋃ j, range (fun z => (C.boundary j z : X)) := subset_iUnion _ i
      _ = frontier K := C.frontier_eq.symm
      _ ⊆ K := frontier_subset_closure.trans C.closed.closure_eq.subset
  have hCont (i : I) : ContinuousOn (f i) {z : ℂ | a i ≤ ‖z‖ ∧ ‖z‖ ≤ b i} :=
    continuous_subtype_val.comp_continuousOn (fun z hz =>
      ((P i).holomorphic z ((hData i).2.2.2.2.1 hz)).continuousAt.continuousWithinAt)
  have hInj (i : I) : InjOn (f i) {z : ℂ | a i ≤ ‖z‖ ∧ ‖z‖ ≤ b i} := by
    intro u hu v hv h
    exact (P i).injective ((hData i).2.2.2.2.1 hu) ((hData i).2.2.2.2.1 hv) (Subtype.ext h)
  have hEmb (i : I) : IsOpenEmbedding (fun z : ↥(annulus (a i) (b i)) => f i z) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · have hSub : annulus (a i) (b i) ⊆ {z : ℂ | a i ≤ ‖z‖ ∧ ‖z‖ ≤ b i} :=
        fun _ hz => ⟨hz.1.le, hz.2.le⟩
      exact continuousOn_iff_continuous_domRestrict.1 ((hCont i).mono hSub)
    · exact fun u v h => Subtype.ext (hInj i ⟨u.2.1.le, u.2.2.le⟩ ⟨v.2.1.le, v.2.2.le⟩ h)
    · intro S hS
      have hSubVal := (isOpen_annulus (a i) (b i)).isOpenEmbedding_subtypeVal
      have h := (N i).isOpen_intoSurface_image (hSubVal.isOpenMap _ hS)
        (show Subtype.val '' S ⊆ annulus (a i) (b i) from image_subset_iff.2 fun z _ => z.2)
      rw [image_image] at h
      exact h
  have hInside (j : J) : MapsTo (f j.1) (annulus (a j.1) (P j.1).radius) B := by
    have h := (P j.1).image_annulus_inter_connectedComponentIn (hK j.1) j.2 (hData j.1).2.1
      (hData j.1).2.2.1 (hData j.1).2.2.2.1 (hopenA j.1)
    intro z hz
    have hZ : f j.1 z ∈ f j.1 '' annulus (a j.1) (P j.1).radius :=
      mem_image_of_mem _ hz
    rw [← h] at hZ
    exact hZ.2
  have hOuter (i : I) (z : ℂ) (hzR : (P i).radius ≤ ‖z‖) (hzB : ‖z‖ ≤ b i) :
      f i z ∉ B := by
    have hz := (hData i).2.2.2.2.1 ⟨(hData i).2.2.1.le.trans hzR, hzB⟩
    intro hzI
    apply connectedComponentIn_subset Kᶜ x hzI
    rcases hzR.eq_or_lt with hr | hr
    · apply hK i
      have hS : z ∈ sphere (0 : ℂ) (P i).radius := mem_sphere_zero_iff_norm.2 hr.symm
      rw [← range_complex_mul_circle (P i).radius_pos] at hS
      obtain ⟨t, rfl⟩ := hS
      exact ⟨t, congrArg Subtype.val ((P i).boundary t)⟩
    · exact interior_subset ((P i).inside _ hz hr)
  let C' (j : J) : AnnularCappingCollar B :=
    { low := a j.1
      mid := (P j.1).radius
      high := b j.1
      low_pos := (hData j.1).2.1
      low_lt_mid := (hData j.1).2.2.1
      mid_lt_high := (hData j.1).2.2.2.1
      chart := f j.1
      continuousOn := hCont j.1
      injOn := hInj j.1
      openEmbedding := hEmb j.1
      inner := hInside j
      outer := hOuter j.1 }
  refine ⟨C', fun _ => ⟨rfl, rfl⟩, fun j => (hData j.1).2.2.2.2.1, ?_, ?_, ?_⟩
  · intro y hy
    rw [C.frontier_connectedComponentIn_compl_eq_biUnion P x] at hy
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hy
    let z : ℂ := ((P j.1).radius : ℂ) * (t : ℂ)
    have hzMem : z ∈ sphere (0 : ℂ) (P j.1).radius := by
      rw [← range_complex_mul_circle (P j.1).radius_pos]
      exact mem_range_self t
    have hzR : ‖z‖ = (P j.1).radius := mem_sphere_zero_iff_norm.1 hzMem
    refine mem_iUnion.2 ⟨j, z, ⟨?_, ?_⟩, ?_⟩
    · exact hzR ▸ (hData j.1).2.2.1
    · exact hzR ▸ (hData j.1).2.2.2.1
    · exact (congrArg Subtype.val ((P j.1).boundary t)).symm.trans ht
  · intro i j hij
    exact (hSep (fun h => hij (Subtype.ext h))).mono
      (image_subset_iff.2 (hData i.1).2.2.2.2.2)
      (image_subset_iff.2 (hData j.1).2.2.2.2.2)
  · intro j z hz
    have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : ↥(puncturedOpens A) → X) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
    exact (hval _).comp z ((P j.1).holomorphic z (hopenA j.1 hz))

end Thurston
