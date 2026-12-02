module

public import Thurston.Topology.JordanDisc
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # The bounded sides of closed preimage circles for an entire map -/

open Set Metric Bornology TauCeti

namespace Thurston

private theorem compact_filledHull_of_jordan {C : Set ℂ} (hC : IsJordanCurve C) :
    IsCompact (filledHull C) := by
  obtain ⟨e, -, -, hD⟩ := hC.exists_homeomorph_image_sphere
  rw [← hD]
  exact (isCompact_closedBall 0 1).image e.continuous

/-- For a continuous open plane map, a Jordan curve lying over a target
Jordan curve sends its bounded complementary component to the bounded
target component. Compactness of the filled source disc excludes any
image in the unbounded exterior. -/
theorem mapsTo_jordan_inside_of_entire_map
    {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f)
    {C D : Set ℂ} (hC : IsJordanCurve C) (hD : IsJordanCurve D) (hCD : MapsTo f C D) :
    MapsTo f (filledHull C \ C) (filledHull D \ D) := by
  let U := filledHull C \ C
  let P := f '' U
  let K := f '' filledHull C
  let V := (filledHull D)ᶜ
  have hP : IsOpen P := ho _ hC.isClosed.isOpen_filledHull_sdiff
  have hK : IsCompact K := (compact_filledHull_of_jordan hC).image hf
  have hVK : ∃ y, y ∉ filledHull D ∪ K := by
    by_contra! hall
    exact ((compact_filledHull_of_jordan hD).union hK).ne_univ (eq_univ_of_forall hall)
  obtain ⟨y, hy⟩ := hVK
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hV : IsPreconnected V := (isConnected_compl_filledHull hrank hD.isCompact.isBounded).isPreconnected
  have hcover : V ⊆ Kᶜ ∪ P := by
    intro z hz
    by_cases h : z ∈ K
    · right
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨x, ⟨hx, fun hxC => hz (subset_filledHull (hCD hxC))⟩, rfl⟩
    · exact Or.inl h
  have hVK' : V ⊆ Kᶜ := hV.subset_left_of_subset_union hK.isClosed.isOpen_compl hP
    (disjoint_left.2 fun _ hz ⟨x, hx, hzx⟩ => hz ⟨x, hx.1, hzx⟩) hcover
    ⟨y, fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩
  intro x hx
  by_contra houtside
  have hc : f x ∈ closure V := by
    change f x ∈ closure (filledHull D)ᶜ
    rw [hD.closure_compl_filledHull]
    exact houtside
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
    mem_closure_iff_nhds.1 hc P (hP.mem_nhds ⟨x, hx, rfl⟩)
  exact hVK' hz ⟨w, hw.1, rfl⟩

/-- Distinct disjoint compact lifts of one target Jordan curve have
disjoint bounded discs for an entire map. -/
theorem disjoint_filledHull_of_entire_lifts
    {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f)
    {C C' D : Set ℂ} (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hD : IsJordanCurve D)
    (hCD : MapsTo f C D) (hC'D : MapsTo f C' D) (hdisj : Disjoint C C') :
    Disjoint (filledHull C) (filledHull C') := by
  have hsep {E E' : Set ℂ} (hE : IsJordanCurve E) (hED : MapsTo f E D)
      (hE'D : MapsTo f E' D) (hEE' : Disjoint E E') :
      Disjoint (filledHull E) E' := by
    apply disjoint_left.2
    intro x hx hx'
    by_cases h : x ∈ E
    · exact disjoint_left.1 hEE' h hx'
    · exact (mapsTo_jordan_inside_of_entire_map hf ho hE hD hED ⟨hx, h⟩).2 (hE'D hx')
  have hDC' := hsep hC hCD hC'D hdisj
  have hD'C := hsep hC' hC'D hCD hdisj.symm
  have hconn : IsPreconnected (filledHull C) := by
    obtain ⟨e, -, -, he⟩ := hC.exists_homeomorph_image_sphere
    rw [← he]
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image e e.continuous.continuousOn
  apply disjoint_left.2
  intro x hx hx'
  have hsub := hconn.subset_filledHull hDC' ⟨x, hx, hx'⟩
  obtain ⟨y, hy⟩ := hC.nonempty
  exact disjoint_left.1 hD'C (hsub (subset_filledHull hy)) hy

end Thurston
