module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import LiZhongExternal.Topology.InvarianceOfDomain
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Invariance of domain on charted surfaces -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- The local Euclidean invariance of domain theorem implies that
a continuous injection on an open part of a surface has open image. -/
theorem isOpen_image_of_continuousOn_injOn_surface
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y} {U : Set X}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e := chartAt ℂ x
  let g := chartAt ℂ (f x)
  let W := (U ∩ f ⁻¹' g.source) ∩ e.source
  have hWU : W ⊆ U := fun _ hy => hy.1.1
  have hWe : W ⊆ e.source := inter_subset_right
  have hWg : MapsTo f W g.source := fun _ hy => hy.1.2
  have hW : IsOpen W := (hc.isOpen_inter_preimage hU g.open_source).inter e.open_source
  have hxW : x ∈ W := ⟨⟨hx, mem_chart_source ℂ (f x)⟩, mem_chart_source ℂ x⟩
  let V := e '' W
  have hV : IsOpen V := e.isOpen_image_of_subset_source hW hWe
  have hVe : V ⊆ e.target := fun _ ⟨w, hw, eq⟩ => eq ▸ e.map_source (hWe hw)
  have hBack : MapsTo e.symm V W := by
    rintro _ ⟨w, hw, rfl⟩
    simpa only [e.left_inv (hWe hw)] using hw
  let k (z : ℂ) := g (f (e.symm z))
  have hk : ContinuousOn k V :=
    g.continuousOn.comp ((hc.mono hWU).comp (e.symm.continuousOn.mono hVe) hBack)
      (hWg.comp hBack)
  have hki : InjOn k V := fun z hz w hw he =>
    e.symm.injOn (hVe hz) (hVe hw)
      (hi (hWU (hBack hz)) (hWU (hBack hw)) (g.injOn (hWg (hBack hz)) (hWg (hBack hw)) he))
  have hOpen : IsOpen (k '' V) :=
    LiZhongExternal.Topology.invariance_of_domain_finiteDimensional k V hV hk hki
  have hVg : k '' V ⊆ g.target := fun _ ⟨w, hw, eq⟩ => eq ▸ g.map_source (hWg (hBack hw))
  have hImg : g.symm '' (k '' V) = f '' W := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨e.symm w, hBack hw, (g.left_inv (hWg (hBack hw))).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨k (e w), mem_image_of_mem _ (mem_image_of_mem _ hw), ?_⟩
      dsimp [k]
      rw [e.left_inv (hWe hw), g.left_inv (hWg hw)]
  have hOpenW := g.isOpen_image_symm_of_subset_target hOpen hVg
  rw [hImg] at hOpenW
  exact Filter.mem_of_superset (hOpenW.mem_nhds (mem_image_of_mem _ hxW)) (image_mono hWU)

/-- A compact placement restricts to an open embedding on every open
subset of the reference surface that is contained in its domain. -/
theorem isOpenEmbedding_compactPlacement_restrict
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {K U : Set X}
    (hU : IsOpen U) (hUK : U ⊆ K) (J : C(K, Y)) (hJ : Injective J) :
    IsOpenEmbedding (fun x : U => J ⟨x, hUK x.2⟩) := by
  let F (x : U) := J ⟨x, hUK x.2⟩
  have hVal : IsOpenMap (Subtype.val : U → X) := hU.isOpenMap_subtype_val
  have hc : Continuous F := J.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hi : Injective F := fun _ _ he => Subtype.ext (congrArg (Subtype.val : K → X) (hJ he))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ?_
  intro W hW
  classical
  by_cases h : W.Nonempty
  · obtain ⟨p, _⟩ := h
    let f (x : X) := if hx : x ∈ U then F ⟨x, hx⟩ else F p
    have hcomp : f ∘ (Subtype.val : U → X) = F := by
      funext x
      simp [f, x.2]
    have hc' : ContinuousOn f U := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (f ∘ (Subtype.val : U → X))
      rwa [hcomp]
    have hi' : InjOn f U := by
      intro a ha b hb hab
      exact congrArg Subtype.val (hi (by simpa only [f, dite_eq_left ha, dite_eq_left hb] using hab))
    have h := isOpen_image_of_continuousOn_injOn_surface (hVal W hW)
      (hc'.mono (image_subset_iff.2 fun x _ => x.2))
      (hi'.mono (image_subset_iff.2 fun x _ => x.2))
    rw [image_image] at h
    change IsOpen ((f ∘ (Subtype.val : U → X)) '' W) at h
    rwa [hcomp] at h
  · rw [Set.not_nonempty_iff_eq_empty.1 h, image_empty]
    exact isOpen_empty

end Thurston
