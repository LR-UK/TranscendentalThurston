module

public import Thurston.Topology.DiscCentre
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # Put a cap's possible sole puncture at the chart centre -/

open Set Function Metric Topology
noncomputable section

namespace Thurston

private theorem image_eq_of_homeomorph_fixed_off_unit_disc
    (H : ℂ ≃ₜ ℂ) (hH : ∀ z, 1 ≤ ‖z‖ → H z = z)
    {B : Set ℂ} (hB : ball 0 1 ⊆ B) : H '' B = B := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    have hfix : H (H z) = H z :=
      hH _ (le_of_not_gt fun h => hn (hB (mem_ball_zero_iff.2 h)))
    exact hn ((H.injective hfix).symm ▸ hz)
  · intro z hz
    refine ⟨H.symm z, ?_, H.apply_symm_apply z⟩
    by_contra hn
    have hfix : H (H.symm z) = H.symm z :=
      hH _ (le_of_not_gt fun h => hn (hB (mem_ball_zero_iff.2 h)))
    exact hn ((hfix.symm.trans (H.apply_symm_apply z)).symm ▸ hz)

/-- Changing the parametrisation preserves a cap's open disc, closed
disc and boundary circle, and places its possible sole mark at zero. -/
theorem exists_centred_cap_chart
    {X : Type*} [TopologicalSpace X] {P : Set X} {Φ : ℂ → X}
    (hlocal : IsLocalHomeomorph Φ) (hinj : InjOn Φ (closedBall 0 1))
    (hsmall : ((Φ '' closedBall (0 : ℂ) 1) ∩ P).Subsingleton)
    (hboundary : Disjoint (Φ '' sphere (0 : ℂ) 1) P) :
    ∃ e : ℂ → X, IsLocalHomeomorph e ∧ InjOn e (closedBall 0 1) ∧
      e '' ball 0 1 = Φ '' ball 0 1 ∧ e '' closedBall 0 1 = Φ '' closedBall 0 1 ∧
      e '' sphere 0 1 = Φ '' sphere 0 1 ∧
      (e '' closedBall 0 1) ∩ P ⊆ {e 0} := by
  classical
  by_cases hmark : ((Φ '' closedBall (0 : ℂ) 1) ∩ P).Nonempty
  · obtain ⟨_, ⟨z, hz, rfl⟩, hzP⟩ := hmark
    have hzlt : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun he =>
      Set.disjoint_left.1 hboundary (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 he)) hzP
    obtain ⟨H, hH₀, hH⟩ := exists_homeomorph_zero_eq_of_norm_lt_one hzlt
    let e := Φ ∘ H
    have hCb : H '' closedBall (0 : ℂ) 1 = closedBall 0 1 :=
      image_eq_of_homeomorph_fixed_off_unit_disc H hH ball_subset_closedBall
    have hOb : H '' ball (0 : ℂ) 1 = ball 0 1 :=
      image_eq_of_homeomorph_fixed_off_unit_disc H hH subset_rfl
    have hS : H '' sphere (0 : ℂ) 1 = sphere 0 1 := by
      apply subset_antisymm
      · rintro _ ⟨w, hw, rfl⟩
        rwa [hH w (mem_sphere_zero_iff_norm.1 hw).ge]
      · exact fun w hw => ⟨w, hw, hH w (mem_sphere_zero_iff_norm.1 hw).ge⟩
    have himage (S : Set ℂ) : e '' S = Φ '' (H '' S) := by
      change (fun z => Φ (H z)) '' S = _
      exact (Set.image_image Φ (H : ℂ → ℂ) S).symm
    have hC : e '' closedBall (0 : ℂ) 1 = Φ '' closedBall 0 1 := by
      rw [himage, hCb]
    have hO : e '' ball (0 : ℂ) 1 = Φ '' ball 0 1 := by
      rw [himage, hOb]
    have hES : e '' sphere (0 : ℂ) 1 = Φ '' sphere 0 1 := by
      rw [himage, hS]
    refine ⟨e, hlocal.comp H.isOpenEmbedding.isLocalHomeomorph, ?_, hO, hC, hES, ?_⟩
    · intro x hx y hy hxy
      exact H.injective (hinj (hCb ▸ mem_image_of_mem H hx) (hCb ▸ mem_image_of_mem H hy) hxy)
    · rw [hC]
      intro x hx
      exact (hsmall hx ⟨mem_image_of_mem Φ hz, hzP⟩).trans (congrArg Φ hH₀.symm)
  · exact ⟨Φ, hlocal, hinj, rfl, rfl, rfl, fun x hx => (hmark ⟨x, hx⟩).elim⟩

end Thurston
