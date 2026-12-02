module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Radial extension of a circle homeomorphism across the disc -/

open Set Function Metric Topology
noncomputable section

namespace Thurston

private def fillZero (h : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ ({0}ᶜ : Set ℂ) then (h ⟨z, hz⟩ : ℂ) else 0

private theorem norm_fillZero (h : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set ℂ))
    (hn : ∀ z, ‖(h z : ℂ)‖ = ‖(z : ℂ)‖) (x : ℂ) : ‖fillZero h x‖ = ‖x‖ := by
  by_cases hx : x ∈ ({0}ᶜ : Set ℂ)
  · simpa only [fillZero, dite_eq_left hx] using hn ⟨x, hx⟩
  · have h0 : x = 0 := by simpa using hx
    subst x
    simp [fillZero]

private theorem continuous_fillZero (h : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set ℂ))
    (hn : ∀ z, ‖(h z : ℂ)‖ = ‖(z : ℂ)‖) : Continuous (fillZero h) := by
  have hs : ContinuousOn (fillZero h) ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.continuous).congr fun z => by simp [fillZero, z.2]
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun z hz => ?_⟩
    have h0 : fillZero h 0 = 0 := by simp [fillZero]
    rwa [h0, dist_zero_right, norm_fillZero h hn, ← dist_zero_right]
  · exact hs.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)

private theorem fillZero_inv_apply (h : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set ℂ)) (z : ℂ) :
    fillZero h.symm (fillZero h z) = z := by
  by_cases hz : z ∈ ({0}ᶜ : Set ℂ)
  · have he := congrArg Subtype.val (h.symm_apply_apply ⟨z, hz⟩)
    simp only [fillZero, dite_eq_left hz]
    rw [dite_eq_left (h ⟨z, hz⟩).2]
    exact he
  · have h0 : z = 0 := by simpa using hz
    subst z
    simp [fillZero]

/-- A homeomorphism of the unit circle extends radially to the plane,
preserving the norm. In particular, it extends across the closed disc. -/
theorem exists_radial_homeomorph_extending_circle
    (h : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, ‖H z‖ = ‖z‖) ∧
      ∀ x : sphere (0 : ℂ) 1, H x = (h x : ℂ) := by
  let P := homeomorphUnitSphereProd ℂ
  let T := (P.trans (h.prodCongr (Homeomorph.refl _))).trans P.symm
  have hTnorm (z : ({0}ᶜ : Set ℂ)) : ‖(T z : ℂ)‖ = ‖(z : ℂ)‖ := by
    change ‖(P.symm (h (P z).1, (P z).2) : ℂ)‖ = ‖(z : ℂ)‖
    have hPos : 0 < ((P z).2 : ℝ) := (P z).2.2
    rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, Real.norm_eq_abs,
      abs_of_pos hPos, mem_sphere_zero_iff_norm.1 (h (P z).1).2, mul_one,
      homeomorphUnitSphereProd_apply_snd_coe]
  let H : ℂ ≃ₜ ℂ :=
    { toFun := fillZero T
      invFun := fillZero T.symm
      left_inv := fillZero_inv_apply T
      right_inv := fillZero_inv_apply T.symm
      continuous_toFun := continuous_fillZero T hTnorm
      continuous_invFun := continuous_fillZero T.symm fun z =>
        (hTnorm (T.symm z)).symm.trans (congrArg (fun w : ({0}ᶜ : Set ℂ) => ‖(w : ℂ)‖)
          (T.apply_symm_apply z)) }
  refine ⟨H, norm_fillZero T hTnorm, fun x => ?_⟩
  have hx : (x : ℂ) ∈ ({0}ᶜ : Set ℂ) := ne_of_mem_sphere x.2 one_ne_zero
  let z : ({0}ᶜ : Set ℂ) := ⟨x, hx⟩
  have hn := mem_sphere_zero_iff_norm.1 x.2
  have hs : (P z).1 = x := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    simp [z, hn]
  change fillZero T x = (h x : ℂ)
  rw [fillZero, dite_eq_left hx]
  change (P.symm (h (P z).1, (P z).2) : ℂ) = _
  rw [homeomorphUnitSphereProd_symm_apply_coe, hs, homeomorphUnitSphereProd_apply_snd_coe]
  change ‖(x : ℂ)‖ • (h x : ℂ) = _
  rw [hn, one_smul]

end Thurston
