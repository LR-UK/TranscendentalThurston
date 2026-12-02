module

public import Thurston.Proof.ChallengeRealisationAdapter

@[expose] public section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S X₁ X₂ : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace X₁] [ChartedSpace ℂ X₁] [TopologicalSpace X₂] [ChartedSpace ℂ X₂]

/-- Transfer a conjugacy between native marked realisations to their
public functions on their full specified domains. -/
theorem exists_conjugacy_of_nativeRealisation
    {Ω : Opens S} {f : S → S} {A : Set S}
    (R₁ R₂ : Thurston.HolomorphicRealisation (asLocalMap Ω f) A)
    (e₁ : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₁)
    (e₂ : R₂.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂)
    {V₁ : Opens X₁} {V₂ : Opens X₂} {g₁ : X₁ → X₁} {g₂ : X₂ → X₂}
    (hV₁ : (V₁ : Set X₁) = (R₁.markSource.trans e₁.toHomeomorph) '' (Ω : Set S))
    (hV₂ : (V₂ : Set X₂) = (R₂.markSource.trans e₂.toHomeomorph) '' (Ω : Set S))
    (hG₁ : ∀ x ∈ (Ω : Set S), g₁ (e₁ (R₁.markSource x)) = e₁ (R₁.markTarget (f x)))
    (hG₂ : ∀ x ∈ (Ω : Set S), g₂ (e₂ (R₂.markSource x)) = e₂ (R₂.markTarget (f x)))
    (c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier)
    (hDomain : ∀ u, R₂.markSource.symm (c u) ∈ (Ω : Set S) ↔
      R₁.markSource.symm u ∈ (Ω : Set S))
    (hCommute : ∀ u, R₁.markSource.symm u ∈ (Ω : Set S) →
      R₂.markTarget ((asLocalMap Ω f).totalize (R₂.markSource.symm (c u))) =
        c (R₁.markTarget ((asLocalMap Ω f).totalize (R₁.markSource.symm u)))) :
    ∃ C : X₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂,
      C '' (V₁ : Set X₁) = V₂ ∧ ∀ z ∈ V₁, g₂ (C z) = C (g₁ z) := by
  let C := e₁.symm.trans (c.trans e₂)
  have hMap (u : R₁.carrier) : C (e₁ u) = e₂ (c u) := by
    change e₂ (c (e₁.symm (e₁ u))) = e₂ (c u)
    rw [e₁.symm_apply_apply]
  have hV₁' (u : R₁.carrier) : e₁ u ∈ (V₁ : Set X₁) ↔ R₁.markSource.symm u ∈ (Ω : Set S) := by
    rw [hV₁, Homeomorph.image_eq_preimage_symm]
    change R₁.markSource.symm (e₁.symm (e₁ u)) ∈ (Ω : Set S) ↔ _
    rw [e₁.symm_apply_apply]
  have hV₂' (u : R₂.carrier) : e₂ u ∈ (V₂ : Set X₂) ↔ R₂.markSource.symm u ∈ (Ω : Set S) := by
    rw [hV₂, Homeomorph.image_eq_preimage_symm]
    change R₂.markSource.symm (e₂.symm (e₂ u)) ∈ (Ω : Set S) ↔ _
    rw [e₂.symm_apply_apply]
  refine ⟨C, ?_, ?_⟩
  · have hMem (x : X₁) : C x ∈ (V₂ : Set X₂) ↔ x ∈ (V₁ : Set X₁) := by
      obtain ⟨u, rfl⟩ := e₁.surjective x
      change C (e₁ u) ∈ (V₂ : Set X₂) ↔ e₁ u ∈ (V₁ : Set X₁)
      rw [hMap, hV₂', hV₁', hDomain]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hMem x).2 hx
    · intro hy
      exact ⟨C.symm y, (hMem _).1 (by rwa [C.apply_symm_apply]), C.apply_symm_apply y⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := show z ∈ (R₁.markSource.trans e₁.toHomeomorph) '' (Ω : Set S) by
      rwa [← hV₁]
    let u := R₁.markSource x
    let y := R₂.markSource.symm (c u)
    have hu : R₁.markSource.symm u ∈ (Ω : Set S) := by simpa only [u, Homeomorph.symm_apply_apply] using hx
    have hy : y ∈ (Ω : Set S) := (hDomain u).2 hu
    have h₀ (z : S) (hz : z ∈ (Ω : Set S)) : (asLocalMap Ω f).totalize z = f z :=
      (asLocalMap Ω f).totalize_eq hz
    have hc := hCommute u hu
    change R₂.markTarget ((asLocalMap Ω f).totalize y) =
      c (R₁.markTarget ((asLocalMap Ω f).totalize (R₁.markSource.symm (R₁.markSource x)))) at hc
    rw [Homeomorph.symm_apply_apply, h₀ y hy, h₀ x hx] at hc
    change g₂ (C (e₁ u)) = C (g₁ (e₁ u))
    calc
      g₂ (C (e₁ u)) = g₂ (e₂ (R₂.markSource y)) := by rw [hMap]; simp only [y, Homeomorph.apply_symm_apply]
      _ = e₂ (R₂.markTarget (f y)) := hG₂ y hy
      _ = e₂ (c (R₁.markTarget (f x))) := congrArg e₂ hc
      _ = C (g₁ (e₁ u)) := by rw [show g₁ (e₁ u) = e₁ (R₁.markTarget (f x)) from hG₁ x hx, hMap]

end TranscendentalThurston

