module

public import Thurston.Proof.ChallengeQCEquivalence
public import Thurston.Proof.ChallengeConjugacyAdapter
public import Thurston.Proof.ChallengeFiniteTypeAdapter
public import Thurston.Proof.FiniteTypeRigidityThin
public import LiZhongQC.Lemmas.SchottkyClosedGenus

@[expose] public section

open Set Function Topology SurfaceDynamics
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]


/-- Theorem 2.2, rigidity. Any two realisations are conformally
conjugate on their full domains. -/
theorem marked_thurston_rigidity_verified [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ) ω S]
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite)
    (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A)
    {Y₁ Y₂ : RiemannSurface.{u}}
    {V₁ : TopologicalSpace.Opens Y₁.carrier} {V₂ : TopologicalSpace.Opens Y₂.carrier}
    {g₁ : Y₁.carrier → Y₁.carrier} {g₂ : Y₂.carrier → Y₂.carrier}
    (h₁ : IsRealisationOf g₁ V₁ f Ω A) (h₂ : IsRealisationOf g₂ V₂ f Ω A) :
    ∃ c : Y₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y₂.carrier,
      c '' (V₁ : Set Y₁.carrier) = V₂ ∧ ∀ z ∈ V₁, g₂ (c z) = c (g₁ z) := by
  classical
  let F := asLocalMap Ω f
  let E := hA.toFinset
  have hE : (E : Set S) = A := hA.coe_toFinset
  have hS : F.singularValues ⊆ (E : Set S) := by
    rw [hE]
    exact hSing
  have hMarked : ∀ z : F.source, (z : S) ∈ (E : Set S) → F.map z ∈ (E : Set S) := by
    intro z hz
    rw [hE] at hz ⊢
    exact hForward ⟨hz, z.property⟩
  have hLocal : Thurston.LocalMap.IsLocallyFactorisedQuasiregular F :=
    isLocallyFactorisedQuasiregular_of_quasiregularOn
      (fun ψ h => (analyticallyQuasiregularOn_iff_isQuasiconformal ψ).1 h) hf.1
  have hFactor : Thurston.LocalMap.IsFactorisedQuasiregular F :=
    Thurston.LocalMap.isFactorisedQuasiregular_of_local_factorisation hΩ hLocal
  obtain ⟨m, hm⟩ := hFactor
  have hContinuous : Continuous F.map := continuous_asLocalMap_of_quasiregularOn hf.1
  have hOpen : IsOpenMap F.map := hf.2.1
  obtain ⟨⟨K, hK, hQC⟩, hDiscrete⟩ :=
    Thurston.geometric_quasiregularity_of_marked_pullback hContinuous hOpen
      E.finite_toSet.isClosed hS m hm
  obtain ⟨genus, hGenus⟩ := LiZhongQC.closed_surface_has_genus (S := S)
  have h₁' : IsRealisationOf g₁ V₁ f Ω (E : Set S) := by simpa only [hE] using h₁
  have h₂' : IsRealisationOf g₂ V₂ f Ω (E : Set S) := by simpa only [hE] using h₂
  obtain ⟨R₁, e₁, hV₁, hG₁⟩ := exists_nativeRealisation_of_isRealisationOf
    (fun ψ h => (analyticallyQuasiregularOn_iff_isQuasiconformal ψ).1 h) h₁'
  obtain ⟨R₂, e₂, hV₂, hG₂⟩ := exists_nativeRealisation_of_isRealisationOf
    (fun ψ h => (analyticallyQuasiregularOn_iff_isQuasiconformal ψ).1 h) h₂'
  obtain ⟨c, ⟨_, hDomain, hCommute⟩, _⟩ :=
    Thurston.TeichM.marked_finiteType_thurston_rigidity hGenus hContinuous hOpen hΩ hProper
      (noIsolatedRemovableSingularities_of_finiteType hf) hS hMarked
      hK hQC hDiscrete R₁ R₂
  exact exists_conjugacy_of_nativeRealisation R₁ R₂ e₁ e₂ hV₁ hV₂ hG₁ hG₂ c hDomain hCommute


end TranscendentalThurston

