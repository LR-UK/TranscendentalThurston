module

public import Thurston.Proof.ChallengeObstructionAdapter
public import Thurston.Proof.ChallengeQCEquivalence
public import Thurston.Proof.ChallengeRealisationAdapter
public import Thurston.Proof.ChallengeFiniteTypeAdapter
public import Thurston.Proof.FiniteTypeRigidityThin
public import Thurston.Obstruction.LargeAnnuliNonrealisation
public import LiZhongQC.Lemmas.SchottkyClosedGenus

@[expose] public section

open Set Filter Function Topology SurfaceDynamics Thurston LiZhongQC
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S] [SecondCountableTopology S]
  [IsManifold 𝓘(ℂ) ω S]

/-- A finite-type realisation rules out a stable multicurve with
spectral radius at least one. The large annuli used for this direction
are constructed on the original marked surface. -/
theorem no_thurstonObstruction_of_marked_realisation
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite)
    (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A) :
    IsRealised f Ω A → ¬ HasThurstonObstruction Ω A f := by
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
  obtain ⟨m, hm⟩ := Thurston.LocalMap.isFactorisedQuasiregular_of_local_factorisation hΩ hLocal
  have hContinuous : Continuous F.map := continuous_asLocalMap_of_quasiregularOn hf.1
  have hOpen : IsOpenMap F.map := hf.2.1
  obtain ⟨⟨K, hK, hQC⟩, hDiscrete⟩ :=
    Thurston.geometric_quasiregularity_of_marked_pullback hContinuous hOpen
      E.finite_toSet.isClosed hS m hm
  obtain ⟨g, hg⟩ := LiZhongQC.closed_surface_has_genus (S := S)
  obtain ⟨hex, hP, hI⟩ := Thurston.TeichM.exists_finiteType_pullback_hyp
    hg hContinuous hOpen hΩ hProper (noIsolatedRemovableSingularities_of_finiteType hf)
    hS hMarked hK hQC hDiscrete
  obtain ⟨p, hp⟩ := exists_isHoloDiscCover_punctured (X := Thurston.LZBridge.closedRS S) E hg rfl hex
  have hOb := hasThurstonObstruction_iff_native hMarked hContinuous hS hp
  obtain ⟨x₀, y, hy, hinf⟩ := Thurston.exists_infinite_fibre_in_regular_component_of_islands
    hP.continuous E.finite_toSet.isClosed hP.isolated hI hΩ
  suffices h : IsRealised f Ω (E : Set S) → ¬ HasThurstonObstruction Ω (E : Set S) f by
    rwa [hE] at h
  rintro ⟨Y, V, g', hr⟩ hObs
  obtain ⟨R, _, _, _⟩ := exists_nativeRealisation_of_isRealisationOf
    (fun ψ h => (analyticallyQuasiregularOn_iff_isQuasiconformal ψ).1 h) hr
  exact Thurston.TeichM.no_thurstonObstruction_of_realisation_of_large_annuli
    hg hex hP hy hinf (Thurston.TeichM.hasLargeMarkedAnnuli_of_nonexceptional hg hex)
    ⟨R⟩ (hOb.1 hObs)

end TranscendentalThurston


