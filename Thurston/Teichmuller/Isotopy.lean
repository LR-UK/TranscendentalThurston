module

public import TauCeti.Topology.Homotopy.Isotopy.Basic

@[expose] public section

/-! # Isotopy to the identity relative to the marks

A homeomorphism `h` of `S` is *isotopic to the identity relative to `A`* if there is an ambient
isotopy `Φ_t` of `S` (Tau Ceti's `TauCeti.AmbientIsotopy`: a homotopy from the identity whose
level-preserving total map is a homeomorphism) with `Φ_1 = h` and `Φ_t(a) = a` for every `t` and
every `a ∈ A`. The marks are fixed individually, so labels are preserved: this is the convention
for `Teich(S, A)` with labelled marks.
-/

open TauCeti unitInterval

namespace Thurston

variable {S : Type*} [TopologicalSpace S]

/-- `h` is isotopic to the identity through homeomorphisms fixing every point of `A`. -/
def IsotopicToIdRel (A : Set S) (h : S ≃ₜ S) : Prop :=
  ∃ Φ : AmbientIsotopy S, (∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) ∧ ∀ x, Φ.final x = h x

/-- An ambient isotopy fixing `A` pointwise maps `Aᶜ` into `Aᶜ` at every time. -/
theorem apply_not_mem_of_fixes {A : Set S} {Φ : AmbientIsotopy S}
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) (t : I) {y : S} (hy : y ∉ A) :
    Φ.toContinuousMap (t, y) ∉ A := by
  intro h
  apply hy
  have hinj := (Φ.isHomeomorph_apply t).injective
  have heq : Φ.toContinuousMap (t, y) = Φ.toContinuousMap (t, Φ.toContinuousMap (t, y)) :=
    (hΦA t _ h).symm
  have hy' : y = Φ.toContinuousMap (t, y) := hinj heq
  rw [hy']
  exact h

/-- The inverse of an ambient isotopy fixing `A` pointwise also fixes `A` pointwise. -/
theorem symm_fixes {A : Set S} {Φ : AmbientIsotopy S}
    (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    ∀ t : I, ∀ a ∈ A, Φ.symm.toContinuousMap (t, a) = a := fun t a ha => by
  have := Φ.symm_apply_apply_slice t a
  rwa [hΦA t a ha] at this

namespace IsotopicToIdRel

variable {A : Set S}

/-- The relation only depends on the values of `h`. -/
theorem congr {h h' : S ≃ₜ S} (hh : IsotopicToIdRel A h) (heq : ∀ x, h x = h' x) :
    IsotopicToIdRel A h' := by
  obtain ⟨Φ, hA, hΦ⟩ := hh
  exact ⟨Φ, hA, fun x => (hΦ x).trans (heq x)⟩

theorem refl (A : Set S) : IsotopicToIdRel A (Homeomorph.refl S) :=
  ⟨AmbientIsotopy.refl S, fun t a _ => AmbientIsotopy.refl_apply (t, a),
    fun x => AmbientIsotopy.final_refl x⟩

/-- Composition: `h₂ ∘ h₁`. -/
theorem trans {h₁ h₂ : S ≃ₜ S} (h₁₂ : IsotopicToIdRel A h₁) (h₂₂ : IsotopicToIdRel A h₂) :
    IsotopicToIdRel A (h₁.trans h₂) := by
  obtain ⟨Φ, hΦA, hΦ⟩ := h₁₂
  obtain ⟨Ψ, hΨA, hΨ⟩ := h₂₂
  refine ⟨Φ.trans Ψ, fun t a ha => ?_, fun x => ?_⟩
  · rw [AmbientIsotopy.trans_apply, hΦA t a ha, hΨA t a ha]
  · rw [AmbientIsotopy.final_trans, hΦ, hΨ]
    rfl

/-- Inverse. -/
theorem symm {h : S ≃ₜ S} (hh : IsotopicToIdRel A h) : IsotopicToIdRel A h.symm := by
  obtain ⟨Φ, hΦA, hΦ⟩ := hh
  refine ⟨Φ.symm, symm_fixes hΦA, fun y => ?_⟩
  have := Φ.symm_final_final (h.symm y)
  rwa [hΦ, Homeomorph.apply_symm_apply] at this

/-- An isotopy relative to `A` fixes every mark: labels are preserved. -/
theorem apply_eq {h : S ≃ₜ S} (hh : IsotopicToIdRel A h) {a : S} (ha : a ∈ A) : h a = a := by
  obtain ⟨Φ, hΦA, hΦ⟩ := hh
  rw [← hΦ, AmbientIsotopy.final_apply, hΦA 1 a ha]

end IsotopicToIdRel

end Thurston
