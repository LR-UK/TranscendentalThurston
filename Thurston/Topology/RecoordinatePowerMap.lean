module

public import Thurston.Topology.PuncturedPowerPreimage
public import Thurston.Topology.PuncturedCoordinateExtension
public import TauCeti.Topology.Covering.PuncturedDisc
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-! # Changing the target coordinate of a local power map -/

open Set Function Metric Topology TauCeti

noncomputable section
namespace Thurston

private def punctureAtZero {U : Set ℂ} (h0 : 0 ∈ U) :
    ↥(U \ {0}) ≃ₜ ({(⟨0, h0⟩ : U)}ᶜ : Set U) where
  toFun z := ⟨⟨z, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
  invFun z := ⟨z, z.1.2, fun h => z.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A change of target chart fixing the branch value can be absorbed
into the source chart of a power map. -/
theorem exists_homeomorph_recoordinate_npow
    {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (a : U ≃ₜ ball (0 : ℂ) 1) (ha : (a ⟨0, h0⟩ : ℂ) = 0)
    {d : ℕ} (hd : d ≠ 0) :
    ∃ E : ↥((fun z : ℂ => z ^ d) ⁻¹' U) ≃ₜ ball (0 : ℂ) 1,
      (∀ z : ↥((fun z : ℂ => z ^ d) ⁻¹' U), (E z : ℂ) ^ d = (a ⟨(z : ℂ) ^ d, z.2⟩ : ℂ)) ∧
      (∀ z : ↥((fun z : ℂ => z ^ d) ⁻¹' U), (z : ℂ) = 0 → (E z : ℂ) = 0) := by
  let G (z : ℂ) := z ^ d
  let S : Set ℂ := G ⁻¹' U
  let D : Set ℂ := ball 0 1
  let U' : Set ℂ := U \ {0}
  let D' : Set ℂ := D \ {0}
  let W : Set ℂ := G ⁻¹' U'
  have hS : 0 ∈ S := by change (0 : ℂ) ^ d ∈ U; rw [zero_pow hd]; exact h0
  have hD : (0 : ℂ) ∈ D := mem_ball_self one_pos
  let z₀ : S := ⟨0, hS⟩
  let u₀ : U := ⟨0, h0⟩
  let v₀ : D := ⟨0, hD⟩
  have ha₀ : a u₀ = v₀ := Subtype.ext ha
  have ha' (x : U) : x ∈ ({u₀}ᶜ : Set U) ↔ a x ∈ ({v₀}ᶜ : Set D) := by
    simp only [mem_compl_iff, mem_singleton_iff, ← ha₀, a.injective.eq_iff]
  let a' : U' ≃ₜ D' := (punctureAtZero h0).trans
    ((a.subtype ha').trans (punctureAtZero hD).symm)
  have hDconn : IsConnected D' :=
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) 0 one_pos).isConnected
  have hUconn : IsConnected U' := by
    let _ : ConnectedSpace D' := isConnected_iff_connectedSpace.1 hDconn
    exact isConnected_iff_connectedSpace.2 (a'.symm.surjective.connectedSpace a'.symm.continuous)
  let _ : ConnectedSpace W :=
    isConnected_iff_connectedSpace.1 (isConnected_preimage_npow_sdiff_zero hU h0 hUconn hd)
  let p' : W → D' := a' ∘ U'.restrictPreimage G
  have hsub : U' ⊆ ({0}ᶜ : Set ℂ) := fun _ h => h.2
  have hcov : IsCoveringMap p' :=
    (((isCoveringMapOn_npow d (Nat.cast_ne_zero.2 hd : (d : ℂ) ≠ 0)).mono
      hsub).isCoveringMap_restrictPreimage).homeomorph_comp a'
  let w : D' := puncturedDiscBasepoint
  let w' := a'.symm w
  have hcard : Nat.card (p' ⁻¹' {w}) = d := by
    have himage : Subtype.val '' (p' ⁻¹' {w}) =
        (Polynomial.nthRootsFinset d (w' : ℂ) : Set ℂ) := by
      ext z
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hd)]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h : U'.restrictPreimage G u = w' := a'.injective
          ((mem_singleton_iff.1 hu).trans (a'.apply_symm_apply w).symm)
        exact congrArg Subtype.val h
      · intro hz
        let u : W := ⟨z, by change z ^ d ∈ U'; rw [hz]; exact w'.2⟩
        refine ⟨u, mem_singleton_iff.2 ?_, rfl⟩
        exact (congrArg a' (Subtype.ext hz)).trans (a'.apply_symm_apply w)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (w' : ℂ) (Nat.pos_of_ne_zero hd)
    rw [← Nat.card_image_of_injective Subtype.val_injective, himage, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, (Complex.isPrimitiveRoot_exp d hd).card_nthRootsFinset_of_pow_eq hα w'.2.2]
  obtain ⟨e, he⟩ := (hcov.exists_homeomorph_puncturedDiscPow_comp_eq_iff hd w).2 hcard
  have hWD : W = S \ {0} := by
    ext z
    change (z ^ d ∈ U ∧ z ^ d ≠ 0) ↔ (z ^ d ∈ U ∧ z ≠ 0)
    simp [pow_eq_zero_iff hd]
  let T : W ≃ₜ ({z₀}ᶜ : Set S) := (Homeomorph.setCongr hWD).trans (punctureAtZero hS)
  let E' : ({z₀}ᶜ : Set S) ≃ₜ ({v₀}ᶜ : Set D) :=
    T.symm.trans (e.trans (punctureAtZero hD))
  have hpre : G ⁻¹' D = D := by
    ext z
    simp only [D, G, mem_preimage, mem_ball_zero_iff, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg z) hd
  let q : D → D := D.restrictPreimage G ∘ Homeomorph.setCongr hpre.symm
  let p : S → D := a ∘ U.restrictPreimage G
  have hGc : Continuous G := continuous_pow d
  have hGcl : IsClosedMap G := isClosedMap_pow ℂ d
  have hp : Continuous p := a.continuous.comp hGc.restrictPreimage
  have hq : Continuous q := hGc.restrictPreimage.comp (Homeomorph.setCongr hpre.symm).continuous
  have hpcl : IsClosedMap p := a.isClosedMap.comp (hGcl.restrictPreimage U)
  have hqcl : IsClosedMap q := (hGcl.restrictPreimage D).comp (Homeomorph.setCongr hpre.symm).isClosedMap
  have hp₀ : p z₀ = v₀ := (congrArg a (Subtype.ext (zero_pow hd))).trans ha₀
  have hq₀ : q v₀ = v₀ := Subtype.ext (zero_pow hd)
  have hs₀ : p ⁻¹' {p z₀} = {z₀} := by
    ext z
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro h
      apply Subtype.ext
      have hpz := congrArg Subtype.val (a.injective h)
      change (z : ℂ) ^ d = (0 : ℂ) ^ d at hpz
      rw [zero_pow hd, pow_eq_zero_iff hd] at hpz
      exact hpz
    · rintro rfl
      rfl
  have ht₀ : q ⁻¹' {q v₀} = {v₀} := by
    ext z
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, hq₀]
    constructor
    · intro h
      apply Subtype.ext
      exact (pow_eq_zero_iff hd).1 (congrArg Subtype.val h)
    · rintro rfl
      exact hq₀
  have hE' (x : ({z₀}ᶜ : Set S)) : q (E' x) = p x := by
    apply Subtype.ext
    have h := congrArg Subtype.val (congrFun he (T.symm x))
    rw [Function.comp_apply, coe_puncturedDiscPow_apply] at h
    exact h
  obtain ⟨E, hE0, -, hE⟩ := exists_homeomorph_extending_punctured_coordinate
    hp hq hpcl hqcl hs₀ ht₀ (hp₀.trans hq₀.symm) E' hE'
  refine ⟨E, fun z => congrArg Subtype.val (congrFun hE z), ?_⟩
  intro z hz
  have h : z = z₀ := Subtype.ext hz
  rw [h]
  exact congrArg Subtype.val hE0

end Thurston
