module

public import Thurston.Topology.DiscSideComponents
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-! # Interior of an embedded closed disk -/

open Set Metric Topology Function

namespace Thurston

/-- A point on the boundary circle of an embedded disk remains on the
boundary of its image in the ambient surface. -/
theorem interior_image_closedUnitDisc
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {F : ℂ → X} (hF : Continuous F) (hi : InjOn F (closedBall 0 1)) :
    interior (F '' closedBall 0 1) = F '' ball 0 1 := by
  let A := closedBall (0 : ℂ) 1
  let B := F '' A
  have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let e : A ≃ B := Equiv.ofBijective (fun z : A => ⟨F z, ⟨z, z.2, rfl⟩⟩)
    ⟨fun x y he => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val he)),
      fun y => by obtain ⟨z, hz, he⟩ := y.2; exact ⟨⟨z, hz⟩, Subtype.ext he⟩⟩
  have he : Continuous e := (hF.comp continuous_subtype_val).subtype_mk _
  let h := he.homeoOfEquivCompactToT2
  have hBall : interior A = ball (0 : ℂ) 1 := interior_closedBall _ (by norm_num)
  refine subset_antisymm ?_ ?_
  · intro y hy
    let b : B := ⟨y, interior_subset hy⟩
    let z := h.symm b
    have heq : h z = b := h.apply_symm_apply b
    have hz : (z : ℂ) ∈ interior A := (h.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl z).mp
      (by rw [heq]; exact hy)
    exact ⟨z, hBall ▸ hz, congrArg Subtype.val heq⟩
  · rintro y ⟨z, hz, rfl⟩
    let a : A := ⟨z, ball_subset_closedBall hz⟩
    exact (h.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl a).mpr (hBall.symm ▸ hz)

end Thurston

