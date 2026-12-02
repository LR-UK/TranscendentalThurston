module

public import Thurston.Levy.ModelCapCollar
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph

@[expose] public section

/-! # Attachment of an open cap along a chart annulus -/

open Set Filter Function Metric Topology TauCeti
noncomputable section

namespace Thurston

/-- An open disc chart with zero or one centred marks can be attached
along its outer annulus. The cap and the overlap are path connected,
and the overlap carries all loops in the cap. -/
theorem pathConnected_and_surjective_of_cap_chart
    {X : Type*} [TopologicalSpace X] {K V : Set X} {r : ℝ} (hr : 1 < r)
    {P : Set ℂ} (hP : P = ∅ ∨ P = {0})
    (H : ↥(ball (0 : ℂ) r \ P) ≃ₜ V)
    (hH : ∀ z : ↥(ball (0 : ℂ) r \ P), (H z : X) ∈ K ↔ (z : ℂ) ∉ closedBall 0 1) :
    IsPathConnected V ∧ IsPathConnected (K ∩ V) ∧
      ∃ x : ↥(K ∩ V), Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (inter_subset_right : K ∩ V ⊆ V)) x) := by
  let A := ball (0 : ℂ) r \ closedBall 0 1
  let D := ball (0 : ℂ) r \ P
  have hA := isPathConnected_outer_annulus hr
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hAP : A ⊆ D := by
    rintro z ⟨hz, hzc⟩
    refine ⟨hz, ?_⟩
    rcases hP with rfl | rfl
    · exact notMem_empty z
    · intro h
      exact hzc (by simp [Set.mem_singleton_iff.1 h])
  let j : C(A, D) := ContinuousMap.inclusion hAP
  have hmodel : PathConnectedSpace D ∧ ∃ x : A, Surjective (FundamentalGroup.map j x) := by
    rcases hP with rfl | rfl
    · have hD : D = ball (0 : ℂ) r := by simp [D]
      haveI : ContractibleSpace D := hD.symm ▸ contractibleSpace_ball hrpos
      letI : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible _
      obtain ⟨x, hx⟩ := hA.nonempty
      exact ⟨inferInstance, ⟨⟨x, hx⟩, fun g => ⟨1, Subsingleton.elim _ _⟩⟩⟩
    · let S := ((convex_ball (0 : ℂ) r).starConvex (mem_ball_self hrpos)).sphereHomotopyEquiv
        one_pos (sphere_subset_ball hr)
      letI : PathConnectedSpace (sphere (0 : ℂ) 1) :=
        (sphereCircleHomeomorph 0 one_pos).symm.pathConnectedSpace
      exact ⟨S.pathConnectedSpace, exists_surjective_fundamentalGroup_punctured_cap_collar hr⟩
  let Ato : A → ↥(K ∩ V) := fun z => ⟨H (j z), (hH (j z)).2 z.2.2, (H (j z)).2⟩
  let Vto : ↥(K ∩ V) → V := fun z => ⟨z, z.2.2⟩
  let Ainv : ↥(K ∩ V) → A := fun z =>
    ⟨H.symm (Vto z), (H.symm (Vto z)).2.1, (hH _).1 (by
      rw [H.apply_symm_apply]
      exact z.2.1)⟩
  let E : A ≃ₜ ↥(K ∩ V) :=
    { toFun := Ato
      invFun := Ainv
      left_inv := fun z => Subtype.ext (congrArg (fun w : D => (w : ℂ)) (H.symm_apply_apply (j z)))
      right_inv := fun z => Subtype.ext (congrArg (fun w : V => (w : X)) (H.apply_symm_apply (Vto z)))
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (H.continuous.comp j.continuous)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (H.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)) }
  let i : C(↥(K ∩ V), V) := ContinuousMap.inclusion inter_subset_right
  have he : i.comp (E : C(A, ↥(K ∩ V))) = (H : C(D, V)).comp j := by
    ext z
    rfl
  letI : PathConnectedSpace D := hmodel.1
  letI : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hA
  refine ⟨isPathConnected_iff_pathConnectedSpace.2 H.pathConnectedSpace,
    isPathConnected_iff_pathConnectedSpace.2 E.pathConnectedSpace, ?_⟩
  obtain ⟨z, hz⟩ := hmodel.2
  refine ⟨E z, ?_⟩
  have hHV : Surjective (FundamentalGroup.map (H : C(D, V)) (j z)) := by
    intro g
    obtain ⟨w, hw⟩ := (FundamentalGroup.homeomorphMulEquiv H (j z)).surjective g
    exact ⟨w, by simpa only [FundamentalGroup.homeomorphMulEquiv_apply,
      FundamentalGroup.mapOfEq_rfl] using hw⟩
  have hf : Surjective (FundamentalGroup.map ((H : C(D, V)).comp j) z) := by
    rw [FundamentalGroup.map_comp]
    exact hHV.comp hz
  rw [← he, FundamentalGroup.map_comp] at hf
  exact Surjective.of_comp hf

end Thurston
