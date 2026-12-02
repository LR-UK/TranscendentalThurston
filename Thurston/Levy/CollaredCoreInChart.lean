module

public import Thurston.Levy.PlanarCoreDiscs
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

/-! # Transport a collared core to the plane in an ambient chart -/

open Set Function Metric Topology Filter TauCeti

namespace Thurston

/-- The compact core and its boundary circles, read in a planar chart. -/
structure PlanarCollaredCore {I : Type*} (L : Set ℂ) (C : I → Set ℂ) : Prop where
  compact : IsCompact L
  interior_nonempty : (interior L).Nonempty
  connected_interior : IsPreconnected (interior L)
  dense_interior : L ⊆ closure (interior L)
  jordan i : IsJordanCurve (C i)
  frontier_eq : frontier L = ⋃ i, C i
  disjoint_boundary : Pairwise fun i j => Disjoint (C i) (C j)
  exterior i (z : ℂ) : z ∈ C i → ∃ W ∈ 𝓝 z, IsPreconnected (W \ L)

/-- An open partial homeomorphism transports the compact core's
frontier, its indexed boundary curves and its local exterior collars. -/
theorem planar_collared_core_of_ambient_chart
    {I X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (C : I → Set X) (e : OpenPartialHomeomorph ℂ X)
    (hK : IsCompact K) (hne : K.Nonempty) (hKT : K ⊆ e.target)
    (hconn : IsPreconnected (interior K)) (hcl : K ⊆ closure (interior K))
    (hJ : ∀ i, IsJordanCurve (C i)) (hFront : frontier K = ⋃ i, C i)
    (hsep : Pairwise fun i j => Disjoint (C i) (C j))
    (hside : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K)) :
    PlanarCollaredCore (e.symm '' K) (fun i => e.symm '' C i) := by
  let L := e.symm '' K
  let C' (i : I) := e.symm '' C i
  have hC (i : I) : C i ⊆ frontier K := by rw [hFront]; exact subset_iUnion C i
  have hCT (i : I) : C i ⊆ e.target := (hC i).trans (hK.isClosed.frontier_subset.trans hKT)
  have hLS : L ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target (hKT hx)
  have hLcomp : IsCompact L := hK.image_of_continuousOn (e.symm.continuousOn.mono hKT)
  have hLc : IsClosed L := hLcomp.isClosed
  have hLK : e.IsImage L K := by
    intro z hz
    constructor
    · intro h
      exact ⟨e z, h, e.left_inv hz⟩
    · rintro ⟨x, hx, he⟩
      rw [← he, e.right_inv (hKT hx)]
      exact hx
  have hLInt : interior L = e.symm '' interior K := by
    have h := hLK.interior.symm_image_eq
    rw [inter_eq_right.2 (interior_subset.trans hKT),
      inter_eq_right.2 (interior_subset.trans hLS)] at h
    exact h.symm
  have hLFront : frontier L = e.symm '' frontier K := by
    have h := hLK.frontier.symm_image_eq
    rw [inter_eq_right.2 (hK.isClosed.frontier_subset.trans hKT),
      inter_eq_right.2 (hLc.frontier_subset.trans hLS)] at h
    exact h.symm
  have hLConn : IsPreconnected (interior L) := by
    rw [hLInt]
    exact hconn.image e.symm (e.symm.continuousOn.mono (interior_subset.trans hKT))
  have hLCl : L ⊆ closure (interior L) := fun z hz =>
    hLK.interior.closure.apply_mem_iff (hLS hz) |>.1 (hcl ((hLK.apply_mem_iff (hLS hz)).2 hz))
  have hLJ (i : I) : IsJordanCurve (C' i) :=
    (hJ i).image (e.symm.continuousOn.mono (hCT i)) (e.symm.injOn.mono (hCT i))
  have hLsep : Pairwise fun i j => Disjoint (C' i) (C' j) := by
    intro i j hij
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.1 (hsep hij) hx (e.symm.injOn (hCT j hy) (hCT i hx) he ▸ hy)
  have hFL : frontier L = ⋃ i, C' i := by
    rw [hLFront, hFront, image_iUnion]
  have hLside (i : I) (z : ℂ) (hz : z ∈ C' i) : ∃ W ∈ 𝓝 z, IsPreconnected (W \ L) := by
    obtain ⟨x, hx, rfl⟩ := hz
    have hxT := hCT i hx
    obtain ⟨W, hW, hWT, hWconn⟩ := hside x (hC i hx) e.target (e.open_target.mem_nhds hxT)
    refine ⟨e.symm '' W, ?_, ?_⟩
    · rw [← e.symm.map_nhds_eq hxT]
      exact Filter.image_mem_map hW
    · have hWL : e.symm '' W \ L = e.symm '' (W \ K) := by
        ext u
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hu⟩
          exact ⟨y, ⟨hy, fun hyK => hu (mem_image_of_mem _ hyK)⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
          exact ⟨mem_image_of_mem _ hy, fun h =>
            hyK ((hLK.symm_apply_mem_iff (hWT hy)).1 h)⟩
      rw [hWL]
      exact hWconn.image e.symm (e.symm.continuousOn.mono (sdiff_subset.trans hWT))
  have hIntNe : (interior K).Nonempty := closure_nonempty_iff.1 (hne.mono hcl)
  have hLIntNe : (interior L).Nonempty := hLInt.symm ▸ hIntNe.image e.symm
  exact ⟨hLcomp, hLIntNe, hLConn, hLCl, hLJ, hFL, hLsep, hLside⟩

/-- The planar coordinates of a compact core contained in one chart
give an outer boundary and disjoint inner Jordan discs. The inner
discs stay in any ball containing the coordinate core. -/
theorem planar_boundary_discs_of_core_in_chart
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    {K : Set X} (C : I → Set X) (e : OpenPartialHomeomorph ℂ X)
    (hK : IsCompact K) (hne : K.Nonempty) (hKT : K ⊆ e.target)
    (hconn : IsPreconnected (interior K)) (hcl : K ⊆ closure (interior K))
    (hJ : ∀ i, IsJordanCurve (C i)) (hFront : frontier K = ⋃ i, C i)
    (hsep : Pairwise fun i j => Disjoint (C i) (C j))
    (hside : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hball : e.symm '' K ⊆ ball c r) :
    let L := e.symm '' K
    let C' (i : I) := e.symm '' C i
    ∃ outer : I, L ⊆ filledHull (C' outer) ∧
      (∀ i, L ⊆ filledHull (C' i) → i = outer) ∧
      (∀ i, i ≠ outer → Disjoint (filledHull (C' i) \ C' i) L) ∧
      (∀ i, filledHull (C' i) ⊆ ball c r) ∧
      (∀ i j, i ≠ outer → j ≠ outer → i ≠ j →
        Disjoint (filledHull (C' i)) (filledHull (C' j))) := by
  have H := planar_collared_core_of_ambient_chart C e hK hne hKT hconn hcl hJ hFront hsep hside
  exact planar_core_outer_boundary_and_inner_caps _ H.compact.isClosed
    (H.interior_nonempty.mono interior_subset) H.connected_interior H.dense_interior
    H.jordan H.frontier_eq H.disjoint_boundary H.exterior hr hball

end Thurston
