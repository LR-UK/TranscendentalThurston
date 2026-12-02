module

public import Thurston.Proof.ChallengeNoObstruction
public import Thurston.Obstruction.MarkedThurstonWithClassicalInputs

@[expose] public section

open Set Filter Function Topology SurfaceDynamics Thurston LiZhongQC
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S] [SecondCountableTopology S]
  [IsManifold 𝓘(ℂ) ω S]

/-- Existence with the classical geometry expressed in the internal
surface coordinates. Every part of the finite-type and obstruction
formulation is the public one. -/
theorem marked_thurston_exists_of_nativeGeometry
    (Ω : TopologicalSpace.Opens S) (A : Set S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hA : A.Finite)
    (hSing : singularValues Ω f ⊆ A) (hForward : MapsTo f (A ∩ Ω) A)
    (geometry : ∀ (B : Finset S) {g : ℕ} (hg : HasGenus S g)
      (hex : ¬ IsExceptionalType g B.card 0), TeichM.MarkedThurstonGeometry (A := B) hg hex) :
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  refine ⟨no_thurstonObstruction_of_marked_realisation Ω A f hΩ hProper hf hA hSing hForward, ?_⟩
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
  suffices h : (¬ HasThurstonObstruction Ω (E : Set S) f) → IsRealised f Ω (E : Set S) by
    rwa [hE] at h
  intro hNo
  have hNative : ¬ Thurston.HasThurstonObstruction hP.forward :=
    fun h => hNo (hOb.2 h)
  obtain ⟨R⟩ := (Thurston.TeichM.marked_transcendental_thurston_of_classical_surface_geometry
    hg hex hP hΩ hI (geometry E hg hex)).1.2 hNative
  exact isRealised_of_nativeRealisation R

/-- The same criterion for the union of the finite singular orbits. -/
theorem transcendental_thurston_exists_of_nativeGeometry
    (Ω : TopologicalSpace.Opens S) (f : S → S)
    (hΩ : (Ω : Set S).Nonempty) (hProper : (Ω : Set S) ≠ univ)
    (hf : FiniteType Ω f) (hFinite : (singularOrbitSet Ω f).Finite)
    (geometry : ∀ (B : Finset S) {g : ℕ} (hg : HasGenus S g)
      (hex : ¬ IsExceptionalType g B.card 0), TeichM.MarkedThurstonGeometry (A := B) hg hex) :
    let A := singularOrbitSet Ω f
    IsRealised f Ω A ↔ ¬ HasThurstonObstruction Ω A f := by
  dsimp only
  let F := asLocalMap Ω f
  have hEq : F.postsingularSet = singularOrbitSet Ω f := asLocalMap_postsingularSet Ω f
  refine marked_thurston_exists_of_nativeGeometry Ω _ f hΩ hProper hf hFinite ?_ ?_ geometry
  · rw [← hEq]
    exact F.singularValues_subset_postsingularSet
  · rw [← hEq]
    intro x hx
    exact F.map_mem_postsingularSet (⟨x, hx.2⟩ : F.source) hx.1

end TranscendentalThurston


