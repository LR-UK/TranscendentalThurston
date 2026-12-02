module

public import Thurston.Topology.PuncturesConnected
public import TauCeti.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # A Riemann surface stays connected after removing isolated points -/

open Set Filter Topology Metric TauCeti

namespace Thurston

/-- Every neighbourhood on a complex surface contains a smaller chart
disc whose punctured part is path connected and nonempty. -/
theorem exists_open_nhd_punctured_isPathConnected
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPathConnected (B \ {x}) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hnear : e '' (U ∩ e.source) ∈ 𝓝 (e x) :=
    e.image_mem_nhds hx (inter_mem hU (e.open_source.mem_nhds hx))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnear
  have htarget : ball (e x) r ⊆ e.target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hsub hz
    exact e.map_source hy.2
  let B := e.symm '' ball (e x) r
  have hB : B ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub hz
    rw [← hyz, e.left_inv hy.2]
    exact hy.1
  have hBx : x ∈ B := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have heq : B \ {x} = e.symm '' (ball (e x) r \ {e x}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro rfl
      exact hne (mem_singleton_iff.2 (e.left_inv hx))
    · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      intro h
      apply hne
      exact mem_singleton_iff.2 ((e.right_inv (htarget hz)).symm.trans
        (congrArg e (mem_singleton_iff.1 h)))
  refine ⟨B, e.isOpen_image_symm_of_subset_target isOpen_ball htarget, hBx, hB, ?_⟩
  rw [heq]
  exact (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
    (e x) hr).image' (e.symm.continuousOn.mono (sdiff_subset.trans htarget))

/-- The open complement of a closed discrete set in a connected complex
surface is preconnected. Isolation is expressed by punctured
neighbourhoods contained in the complement. -/
theorem isPreconnected_of_open_compl_isolated
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [PreconnectedSpace X]
    {S : Set X} (hS : IsOpen S)
    (hiso : ∀ x ∉ S, ∀ᶠ y in 𝓝[≠] x, y ∈ S) :
    IsPreconnected S := by
  have hlocal (x : X) (hx : x ∉ S) (U : Set X) (hU : U ∈ 𝓝 x) :
      ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPathConnected (B ∩ S) := by
    obtain ⟨V, hV, hVS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hiso x hx)
    obtain ⟨B, hBo, hBx, hB, hp⟩ :=
      exists_open_nhd_punctured_isPathConnected (inter_mem hU hV)
    have hEq : B ∩ S = B \ {x} := by
      ext y
      constructor
      · rintro ⟨hy, hyS⟩
        exact ⟨hy, fun h => hx (mem_singleton_iff.1 h ▸ hyS)⟩
      · rintro ⟨hy, hne⟩
        exact ⟨hy, hVS ⟨(hB hy).2, hne⟩⟩
    exact ⟨B, hBo, hBx, hB.trans inter_subset_left, hEq.symm ▸ hp⟩
  have hd : Dense S := by
    intro x
    by_cases hx : x ∈ S
    · exact subset_closure hx
    · apply mem_closure_iff_nhds.2
      intro U hU
      obtain ⟨B, -, -, hBU, hB⟩ := hlocal x hx U hU
      exact hB.nonempty.mono (inter_subset_inter_left _ hBU)
  exact isPreconnected_of_open_dense_local_compl hS hd fun x hx => by
    obtain ⟨B, hBo, hxB, -, hB⟩ := hlocal x hx univ univ_mem
    exact ⟨B, hBo, hxB, hB.isConnected.isPreconnected⟩

end Thurston
