module

public import Thurston.Proof.ChallengeChartAdapter
public import Thurston.Proof.ChallengeOrbitAndLiftBridge
public import Thurston.Teichmuller.Realisation

@[expose] public section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S X : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A realisation on a specified open set determines the native
marked realisation using its two original markings. -/
theorem exists_nativeRealisation_of_isRealisationOf
    (hQC : ∀ h : S ≃ₜ X, AnalyticallyQuasiregularOn univ h → Thurston.IsQuasiconformal h)
    {g : X → X} {V : Opens X} {f : S → S} {Ω : Opens S} {A : Set S}
    (h : IsRealisationOf g V f Ω A) :
    ∃ R : Thurston.HolomorphicRealisation (asLocalMap Ω f) A,
      ∃ e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X,
        (V : Set X) = (R.markSource.trans e.toHomeomorph) '' (Ω : Set S) ∧
        ∀ x ∈ (Ω : Set S), g (e (R.markSource x)) = e (R.markTarget (f x)) := by
  obtain ⟨hg, φ, ψ, hφ, hψ, hC, hI, hV, hF⟩ := h
  let R : Thurston.HolomorphicRealisation (asLocalMap Ω f) A :=
    { carrier := X
      markTarget := φ
      markSource := ψ
      markTarget_qc := hQC φ hφ
      markSource_qc := hQC ψ hψ
      isotopic := (isotopicRel_iff A _).1 hI
      holomorphic := by
        rw [hV] at hg
        refine hg.congr ?_
        rintro _ ⟨x, hx, rfl⟩
        have ht : (asLocalMap Ω f).totalize x = f x := (asLocalMap Ω f).totalize_eq hx
        simp only [comp_apply, Homeomorph.symm_apply_apply, ht, hF x hx]
      conformal := (conformalAEOn_iff_native ψ (Ω : Set S)ᶜ).1 hC }
  exact ⟨R, Diffeomorph.refl 𝓘(ℂ) X ω, hV, hF⟩

/-- From the native realisation construct the function on its whole
open domain as in the public statement. -/
theorem isRealised_of_nativeRealisation
    {f : S → S} {Ω : Opens S} {A : Set S}
    (R : Thurston.HolomorphicRealisation (asLocalMap Ω f) A) :
    IsRealised f Ω A := by
  let Y : RiemannSurface.{u} := ⟨R.carrier⟩
  let V : Opens Y.carrier := ⟨R.markSource '' (Ω : Set S),
    R.markSource.isOpenMap _ Ω.isOpen⟩
  let g : Y.carrier → Y.carrier :=
    R.markTarget ∘ (asLocalMap Ω f).totalize ∘ R.markSource.symm
  refine ⟨Y, V, g, R.holomorphic, R.markTarget, R.markSource,
    analyticallyQuasiregularOn_of_isQuasiconformal R.markTarget_qc,
    analyticallyQuasiregularOn_of_isQuasiconformal R.markSource_qc,
    (conformalAEOn_iff_native R.markSource (Ω : Set S)ᶜ).2 R.conformal,
    (isotopicRel_iff A _).2 R.isotopic, rfl, ?_⟩
  intro x hx
  have ht : (asLocalMap Ω f).totalize x = f x := (asLocalMap Ω f).totalize_eq hx
  simp only [g, comp_apply, Homeomorph.symm_apply_apply, ht]

end TranscendentalThurston

