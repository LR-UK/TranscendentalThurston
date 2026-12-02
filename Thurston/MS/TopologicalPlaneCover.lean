module

public import Thurston.MS.LiftMarking
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

/-! # A disc uniformisation gives a topological universal cover by the plane -/

open Set Function Metric Topology
noncomputable section

namespace Thurston.MS.IsHoloDiscCover

/-- The open disc is homeomorphic to the plane, so disc uniformisation
provides the topological plane cover needed for capping simple loops. -/
theorem exists_topological_plane_cover
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
    (hπ : IsHoloDiscCover A π) :
    ∃ p : ℂ → (Aᶜ : Set X), IsCoveringMap p ∧ Surjective p := by
  have hAll : Tot π A = univ := Set.eq_univ_of_forall fun w =>
    hπ.not_mem w (mem_ball_zero_iff.1 w.2)
  let e : Tot π A ≃ₜ ball (0 : ℂ) 1 :=
    (Homeomorph.setCongr hAll).trans (Homeomorph.Set.univ _)
  let h : ℂ ≃ₜ Tot π A := Homeomorph.unitBall.trans e.symm
  let p := Aᶜ.restrictPreimage (discMap π) ∘ h
  refine ⟨p, hπ.isCoveringMap_tot.comp_homeomorph h, fun y => ?_⟩
  obtain ⟨w, hw, hwπ⟩ := hπ.surj (y : X) y.2
  refine ⟨h.symm (hπ.toTot w hw), ?_⟩
  change Aᶜ.restrictPreimage (discMap π) (h (h.symm (hπ.toTot w hw))) = y
  rw [h.apply_symm_apply]
  exact Subtype.ext hwπ

end Thurston.MS.IsHoloDiscCover
