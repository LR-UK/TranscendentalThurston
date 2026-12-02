module

/- Copyright (c) 2026 Lasse Rempe. Released under Apache 2.0 licence; see LICENSE.
Ported to the Thurston project from BoundedWandering `Surfaces/BKL/PuncturedCovers.lean`
(the punctured-disc covering dichotomy only). -/
public import Thurston.Donor.ELC.ExteriorCoverClassification

@[expose] public section

/-! # Connected coverings of a once-punctured disc

A connected covering of the punctured unit disc is simply connected, or it is conjugate to a
positive integral power map. -/

open Set Function Metric
open scoped Topology
open EremenkoLyubichConstant

namespace SurfaceDynamics.BKL

noncomputable def puncturedUnitDisc : TopologicalSpace.Opens ℂ :=
  ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩

theorem inv_mem_exterior_zero {z : ℂ} (hz : z ∈ puncturedUnitDisc) :
    z⁻¹ ∈ exponentialExterior 0 := by
  change Real.exp 0 < ‖z⁻¹‖
  rw [Real.exp_zero, norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz.2)).mpr (mem_ball_zero_iff.mp hz.1)

theorem inv_mem_puncturedUnitDisc {z : ℂ} (hz : z ∈ exponentialExterior 0) :
    z⁻¹ ∈ puncturedUnitDisc := by
  have hn : 1 < ‖z‖ := by simpa only [exponentialExterior, mem_ofPred_eq, Real.exp_zero] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hn)
  refine ⟨?_, inv_ne_zero hz0⟩
  rw [mem_ball_zero_iff, norm_inv]
  exact (inv_lt_one₀ (norm_pos_iff.mpr hz0)).mpr hn

noncomputable def puncturedDiscExterior : puncturedUnitDisc ≃ₜ exponentialExterior 0 where
  toFun z := ⟨(z : ℂ)⁻¹, inv_mem_exterior_zero z.2⟩
  invFun z := ⟨(z : ℂ)⁻¹, inv_mem_puncturedUnitDisc z.2⟩
  left_inv z := Subtype.ext (inv_inv _)
  right_inv z := Subtype.ext (inv_inv _)
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.inv₀ (fun z => z.2.2)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.inv₀ (fun z => by
      have h := inv_mem_puncturedUnitDisc z.2
      exact fun hz => h.2 (by simp [hz]))) _

@[simp] theorem puncturedDiscExterior_apply (z : puncturedUnitDisc) :
    (puncturedDiscExterior z : ℂ) = (z : ℂ)⁻¹ := rfl

@[simp] theorem puncturedDiscExterior_symm_apply (z : exponentialExterior 0) :
    (puncturedDiscExterior.symm z : ℂ) = (z : ℂ)⁻¹ := rfl



open EremenkoLyubichConstant ExteriorFundamentalGroup ExteriorPowerCover


theorem simplyConnected_of_exterior_covering_subgroup_bot
    {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → exponentialExterior 0}
    (hp : IsCoveringMap p) (e₀ : E)
    (hπ : (FundamentalGroup.map ⟨p, hp.continuous⟩ e₀).range = ⊥) :
    SimplyConnectedSpace E := by
  let q := expCover 0
  have hq : IsCoveringMap q := isCoveringMap_exp_rightHalfPlane 0
  obtain ⟨w₀, hw₀⟩ := (isAddQuotientCoveringMap_expCover 0).surjective (p e₀)
  let : ContractibleSpace (rightHalfPlane 0) :=
    (show Convex ℝ (rightHalfPlane 0) from by
      simpa [rightHalfPlane] using convex_halfSpace_re_gt 0).contractibleSpace
      ⟨(1 : ℂ), by simp [rightHalfPlane]⟩
  let : LocallyPathConnectedSpace (rightHalfPlane 0) :=
    (isOpen_rightHalfPlane 0).locallyPathConnectedSpace
  have hqπ : (FundamentalGroup.map ⟨q, hq.continuous⟩ w₀).range = ⊥ := by
    apply le_antisymm _ bot_le
    rintro x ⟨a, rfl⟩
    rw [Subgroup.mem_bot, Subsingleton.elim a 1, map_one]
  obtain ⟨h, _, _⟩ := exists_homeomorph_of_covering_subgroups hp hq e₀ w₀ hw₀.symm
    (by rw [hπ]; exact bot_le) (by rw [hqπ]; exact bot_le)
  exact h.toHomotopyEquiv.simplyConnectedSpace

theorem puncturedDisc_covering_dichotomy
    {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → puncturedUnitDisc}
    (hp : IsCoveringMap p) (e₀ : E) :
    SimplyConnectedSpace E ∨
      ∃ (d : ℕ), 0 < d ∧ ∃ h : E ≃ₜ puncturedUnitDisc,
        ∀ z, (p z : ℂ) = (h z : ℂ) ^ d := by
  let q := puncturedDiscExterior ∘ p
  have hq : IsCoveringMap q := hp.homeomorph_comp puncturedDiscExterior
  rcases exterior_covering_dichotomy hq e₀ with hπ | ⟨d, hd, e, he⟩
  · exact Or.inl (simplyConnected_of_exterior_covering_subgroup_bot hq e₀ hπ)
  · right
    let e' : E ≃ₜ exponentialExterior 0 := e.trans (.setCongr (by rw [zero_div]))
    let h : E ≃ₜ puncturedUnitDisc := e'.trans puncturedDiscExterior.symm
    refine ⟨d, hd, h, fun z => ?_⟩
    have hh : (e z : ℂ) ^ d = (p z : ℂ)⁻¹ :=
      congrArg Subtype.val (congrFun he z)
    change (p z : ℂ) = ((e z : ℂ)⁻¹) ^ d
    rw [inv_pow, hh, inv_inv]

end SurfaceDynamics.BKL
