module

public import Thurston.Topology.SphereRadialExtension
public import Thurston.Topology.CompactChartHomeomorph

@[expose] public section

/-! # Extend a matching boundary parametrisation across two embedded discs -/

open Set Metric Topology Function
noncomputable section

namespace Thurston

/-- A homeomorphism between the boundary circles of two embedded
closed discs extends to a homeomorphism between the discs. -/
theorem exists_disc_homeomorph_extending_boundary
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {a : ℂ → X} {b : ℂ → Y} (ha : ContinuousOn a (closedBall 0 1)) (hb : ContinuousOn b (closedBall 0 1))
    (ha' : InjOn a (closedBall 0 1)) (hb' : InjOn b (closedBall 0 1))
    (k : (a '' sphere (0 : ℂ) 1 : Set X) ≃ₜ (b '' sphere (0 : ℂ) 1 : Set Y)) :
    ∃ E : (a '' closedBall (0 : ℂ) 1 : Set X) ≃ₜ (b '' closedBall (0 : ℂ) 1 : Set Y),
      ∀ x : (a '' sphere (0 : ℂ) 1 : Set X),
        (E ⟨x, image_mono sphere_subset_closedBall x.2⟩ : Y) = (k x : Y) := by
  let A := compactChartHomeomorph (isCompact_closedBall (0 : ℂ) 1) ha ha'
  let B := compactChartHomeomorph (isCompact_closedBall (0 : ℂ) 1) hb hb'
  let a₀ := compactChartHomeomorph (isCompact_sphere (0 : ℂ) 1) (ha.mono sphere_subset_closedBall)
    (ha'.mono sphere_subset_closedBall)
  let b₀ := compactChartHomeomorph (isCompact_sphere (0 : ℂ) 1) (hb.mono sphere_subset_closedBall)
    (hb'.mono sphere_subset_closedBall)
  let k₀ := (a₀.trans k).trans b₀.symm
  obtain ⟨H, hH, hk⟩ := exists_radial_homeomorph_extending_circle k₀
  have hmaps (x : ℂ) : H x ∈ closedBall (0 : ℂ) 1 ↔ x ∈ closedBall (0 : ℂ) 1 := by
    simp [hH]
  let F : (closedBall (0 : ℂ) 1 : Set ℂ) ≃ₜ (closedBall 0 1 : Set ℂ) :=
    { toFun := fun x => ⟨H x, (hmaps x).2 x.2⟩
      invFun := fun x => ⟨H.symm x, (hmaps (H.symm x)).1 (by rw [H.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (H.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (H.apply_symm_apply x)
      continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨(A.symm.trans F).trans B, fun x => ?_⟩
  let z := a₀.symm x
  have hza : a z = (x : X) := by
    have he := congrArg Subtype.val (a₀.apply_symm_apply x)
    exact he
  have hA : A.symm ⟨x, image_mono sphere_subset_closedBall x.2⟩ =
      (⟨(z : ℂ), sphere_subset_closedBall z.2⟩ : closedBall (0 : ℂ) 1) := by
    apply A.injective
    exact (A.apply_symm_apply _).trans (Subtype.ext hza.symm)
  change (B (F (A.symm ⟨x, image_mono sphere_subset_closedBall x.2⟩)) : Y) = (k x : Y)
  rw [hA]
  change b (H z) = (k x : Y)
  rw [hk z]
  have hK : b₀ (k₀ z) = k x := by
    change b₀ (b₀.symm (k (a₀ z))) = k x
    rw [b₀.apply_symm_apply, a₀.apply_symm_apply]
  exact congrArg Subtype.val hK

end Thurston
