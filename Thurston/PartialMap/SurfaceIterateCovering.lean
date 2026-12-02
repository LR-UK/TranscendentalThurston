module

public import Thurston.PartialMap.IterateCovering
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-! # Iterate coverings on surfaces

On a space modelled on `ℂ`, each point of an open set has an open, simply
connected and locally path-connected neighbourhood inside that set: the inverse
chart image of a small round disc. This discharges the base hypothesis of
`isCoveringMap_restrictPreimage_iterateMap` for a finite set of marks. No
compactness or genus hypothesis is used.
-/

open Set Function Topology Metric

namespace SurfaceDynamics

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Small simply connected open neighbourhoods on a space modelled on `ℂ`. -/
theorem exists_isSimplyConnected_nhds_subset {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSimplyConnected V ∧
      LocallyPathConnectedSpace V := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  set e := chartAt ℂ x
  have hS : IsOpen (e '' (e.source ∩ U)) := e.isOpen_image_source_inter hU
  have hxS : e x ∈ e '' (e.source ∩ U) := ⟨x, ⟨mem_chart_source ℂ x, hx⟩, rfl⟩
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hS (e x) hxS
  have hBt : ball (e x) r ⊆ e.target :=
    hB.trans ((image_mono inter_subset_left).trans e.image_source_eq_target.subset)
  have hVo : IsOpen (e.symm '' ball (e x) r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball hBt
  refine ⟨e.symm '' ball (e x) r, hVo,
    ⟨e x, mem_ball_self hr, e.left_inv (mem_chart_source ℂ x)⟩, ?_, ?_,
    hVo.locallyPathConnectedSpace⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, ⟨hys, hyU⟩, rfl⟩ := hB hz
    rw [e.left_inv hys]
    exact hyU
  · have hsub : e.symm '' ball (e x) r ⊆ e.source :=
      (image_mono hBt).trans e.symm_image_target_eq_source.subset
    have himg : e '' (e.symm '' ball (e x) r) = ball (e x) r :=
      e.image_symm_image_of_subset_target hBt
    have : ContractibleSpace (ball (e x) r) :=
      (convex_ball (e x) r).contractibleSpace ⟨e x, mem_ball_self hr⟩
    exact (e.homeomorphOfImageSubsetSource hsub himg).toHomotopyEquiv.simplyConnectedSpace

namespace LocalMap

/-- **The `j`-th iterate covers the complement of a finite marking on a
surface.** Let `X` be a Hausdorff space modelled on `ℂ`, and `f` a local map with
continuous `f.map`. Let `A` be a finite set containing the singular values with
`f(A ∩ W) ⊆ A`. Then, for every `j`, the endpoint map of `D_j` restricted to the
preimage of `X ∖ A` is a covering of `X ∖ A`. -/
theorem isCoveringMap_restrictPreimage_iterateMap_of_finite [T2Space X]
    (f : LocalMap X) {A : Set X} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A) (j : ℕ) :
    IsCoveringMap ((Aᶜ).restrictPreimage (f.iterateMap j)) :=
  f.isCoveringMap_restrictPreimage_iterateMap hf hsing hA
    (fun _ hx => exists_isSimplyConnected_nhds_subset hAfin.isClosed.isOpen_compl hx) j

end LocalMap

end SurfaceDynamics
