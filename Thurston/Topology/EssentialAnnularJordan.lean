module

public import Thurston.Topology.AnnulusSides
public import Thurston.Topology.JordanDisc
public import Thurston.Topology.AnnulusCircles
public import Thurston.Foliation.Basic
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! # Essential Jordan cores in planar annular coordinates -/

open Set Function Metric Topology TauCeti LiZhongQC

noncomputable section

namespace Thurston

/-- If a Jordan curve in a round annulus does not enclose its centre,
then its whole closed disc still lies in the round annulus. -/
theorem filledHull_subset_annulus_of_not_mem_zero {C : Set ℂ}
    (hC : IsJordanCurve C) {r R : ℝ} (hr : 0 ≤ r)
    (hA : C ⊆ annulus r R) (h0 : (0 : ℂ) ∉ filledHull C) :
    filledHull C ⊆ annulus r R := by
  obtain ⟨x, hx, hMax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty continuous_norm.continuousOn
  have hHull : filledHull C ⊆ closedBall 0 ‖x‖ :=
    (filledHull_subset_closedConvexHull hC.nonempty).trans
      (closedConvexHull_min (fun z hz => mem_closedBall_zero_iff.2 (hMax hz))
        (convex_closedBall _ _) isClosed_closedBall)
  have hDis : Disjoint (closedBall (0 : ℂ) r) C := by
    rw [disjoint_left]
    exact fun z hz hz' => ((hA hz').1.not_ge (mem_closedBall_zero_iff.1 hz))
  have hOut : closedBall (0 : ℂ) r ⊆ (filledHull C)ᶜ := by
    rcases inside_or_outside hC ((convex_closedBall _ _).isPreconnected) hDis with h | h
    · exact (h0 (h (mem_closedBall_self hr)).1).elim
    · exact h
  intro z hz
  refine ⟨lt_of_not_ge fun h => hOut (mem_closedBall_zero_iff.2 h) hz,
    (mem_closedBall_zero_iff.1 (hHull hz)).trans_lt (hA hx).2⟩

/-- An essential loop in an annular chart has a Jordan coordinate curve
around the centre, as soon as its coordinate loop is simple. -/
theorem zero_mem_filledHull_of_essential_annular_loop
    {Y : Type*} [TopologicalSpace Y] {r R : ℝ} (hr : 0 ≤ r)
    {f : ℂ → Y} (hf : ContinuousOn f (annulus r R))
    (γ : C(Circle, ℂ)) (hγ : Function.Injective γ) (hA : range γ ⊆ annulus r R)
    {β : C(Circle, Y)} (hβ : IsEssentialLoop β) (hEq : ∀ θ, f (γ θ) = β θ) :
    (0 : ℂ) ∈ filledHull (range γ) := by
  by_contra h0
  have hC := isJordanCurve_range γ.continuous hγ
  have hSub := filledHull_subset_annulus_of_not_mem_zero hC hr hA h0
  obtain ⟨e, -, -, he⟩ := hC.exists_homeomorph_image_sphere
  let B := closedBall (0 : ℂ) 1
  let K := filledHull (range γ)
  have hE : MapsTo e B K := fun _ hx => he.subset (mem_image_of_mem e hx)
  have hInv : MapsTo e.symm K B := by
    intro z hz
    change z ∈ filledHull (range γ) at hz
    rw [← he] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rwa [e.symm_apply_apply]
  let α : C(Circle, B) :=
    ⟨fun θ => ⟨e.symm (γ θ), hInv (subset_filledHull (mem_range_self θ))⟩,
      (e.symm.continuous.comp γ.continuous).subtype_mk _⟩
  let F : C(B, Y) :=
    ⟨fun z => f (e z), (hf.mono hSub).comp_continuous
      (e.continuous.comp continuous_subtype_val) fun z => hE z.2⟩
  let : ContractibleSpace B := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have heq : F.comp α = β := by
    ext θ
    change f (e (e.symm (γ θ))) = β θ
    rw [e.apply_symm_apply, hEq]
  have hn : (F.comp α).Nullhomotopic := by
    simpa using ((id_nullhomotopic B).comp_left α).comp_right F
  rw [heq] at hn
  obtain ⟨y, hy⟩ := hn
  exact hβ y hy

end Thurston
