module

public import DouadyEarle.Extension

@[expose] public section

/-! # The Douady–Earle correction of a disc map (Earle–McMullen isotopy, step MS-4d)

Let `a` be a homeomorphism of the closed unit disc, with inverse `a'`, and let `ψ = ∂a'` be the
boundary map of the inverse. The *Douady–Earle correction* of `a` is
`T(a) = E(ψ) ∘ a`, with `E` the Douady–Earle extension (Li–Zhong archive `DouadyEarle`). Then:
* `T(a)` is the identity on the unit circle (`correction_boundary`);
* if `a` conjugates a disc automorphism `γ` to a disc automorphism `γ'`, then `T(a)` commutes
  with `γ` (`correction_comm`), by conformal naturality of `E`, used twice and with no inverses.

This is the isotopy in Earle–McMullen, Theorem 1.1, applied to the Beltrami path `a_t`. The
maintainer's route (2026-11-25) uses it without the quasiconformal distortion bound of `E`.
-/

open Metric Complex

namespace Thurston.MS

/-- The boundary map `S¹ → S¹` of a map sending the unit circle into itself. -/
def bdry (f : ℂ → ℂ) (hf : ∀ ζ : Circle, f (ζ : ℂ) ∈ Submonoid.unitSphere ℂ) : Circle → Circle :=
  fun ζ => ⟨f ζ, hf ζ⟩

@[simp] theorem coe_bdry (f : ℂ → ℂ) (hf : ∀ ζ : Circle, f (ζ : ℂ) ∈ Submonoid.unitSphere ℂ)
    (ζ : Circle) : (bdry f hf ζ : ℂ) = f ζ := rfl

/-- **Conformal naturality, commuting form.** If `ψ ∘ ∂γ' = ∂γ ∘ ψ` for disc automorphisms
`γ, γ'`, then `E(ψ) ∘ γ' = γ ∘ E(ψ)` on the closed disc. -/
theorem extension_comm (ψ : Circle → Circle) (hψ : Function.Bijective ψ) (hψc : Continuous ψ)
    (γ γ' : ℂ → ℂ) (hγ : IsDiskAut γ) (hγ' : IsDiskAut γ') (βγ βγ' : Circle → Circle)
    (hβγ : ∀ ζ : Circle, γ (ζ : ℂ) = (βγ ζ : ℂ)) (hβγ' : ∀ ζ : Circle, γ' (ζ : ℂ) = (βγ' ζ : ℂ))
    (hβ : Function.Bijective βγ) (hβ' : Function.Bijective βγ')
    (hcomm : ψ ∘ βγ' = βγ ∘ ψ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    extension ψ (γ' z) = γ (extension ψ z) := by
  have hid : IsDiskAut id := Or.inl isDiskAutPlus_id
  have h1 := extension_naturality ψ id γ' id βγ' hid hγ' (fun _ => rfl) hβγ' hψ hψc
    Function.bijective_id hβ' z hz
  have h2 := extension_naturality ψ γ id βγ id hγ hid hβγ (fun _ => rfl) hψ hψc hβ
    Function.bijective_id z hz
  simp only [Function.id_comp, Function.comp_id, id_eq] at h1 h2
  rw [← h1, ← h2, hcomm]

/-- The Douady–Earle correction `T(a) = E(∂a') ∘ a`. -/
noncomputable def correction (a : ℂ → ℂ) (ψ : Circle → Circle) : ℂ → ℂ :=
  fun z => extension ψ (a z)

/-- `T(a)` is the identity on the unit circle when `ψ` inverts the boundary map of `a`. -/
theorem correction_boundary (a : ℂ → ℂ) (ha : ∀ ζ : Circle, a (ζ : ℂ) ∈ Submonoid.unitSphere ℂ)
    (ψ : Circle → Circle) (hψ : ∀ ζ, ψ (bdry a ha ζ) = ζ) (ζ : Circle) :
    correction a ψ ζ = ζ := by
  have : a (ζ : ℂ) = ((bdry a ha ζ : Circle) : ℂ) := rfl
  simp only [correction, this, extension_eq_boundary, hψ]

/-- **Equivariance of the correction.** If `a ∘ γ = γ' ∘ a` on the closed disc and `ψ`
intertwines the boundary maps (`ψ ∘ ∂γ' = ∂γ ∘ ψ`), then `T(a) ∘ γ = γ ∘ T(a)` on the closed
disc. -/
theorem correction_comm (a : ℂ → ℂ) (ψ : Circle → Circle) (hψ : Function.Bijective ψ)
    (hψc : Continuous ψ) (γ γ' : ℂ → ℂ) (hγ : IsDiskAut γ) (hγ' : IsDiskAut γ')
    (βγ βγ' : Circle → Circle)
    (hβγ : ∀ ζ : Circle, γ (ζ : ℂ) = (βγ ζ : ℂ)) (hβγ' : ∀ ζ : Circle, γ' (ζ : ℂ) = (βγ' ζ : ℂ))
    (hβ : Function.Bijective βγ) (hβ' : Function.Bijective βγ')
    (hcomm : ψ ∘ βγ' = βγ ∘ ψ) (haγ : ∀ z, ‖z‖ ≤ 1 → a (γ z) = γ' (a z))
    (ha : ∀ z, ‖z‖ ≤ 1 → ‖a z‖ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    correction a ψ (γ z) = γ (correction a ψ z) := by
  simp only [correction, haγ z hz]
  exact extension_comm ψ hψ hψc γ γ' hγ hγ' βγ βγ' hβγ hβγ' hβ hβ' hcomm (a z) (ha z hz)

end Thurston.MS
