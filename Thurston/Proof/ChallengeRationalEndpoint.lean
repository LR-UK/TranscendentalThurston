module

public import Thurston.Proof.ChallengeRationalDefinitions
public import Thurston.Obstruction.RelativeSphereQuasiconformalRealisation

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff MatrixGroups

noncomputable section
namespace TranscendentalThurston

local instance challengeRationalEndpointSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ
local instance challengeRationalEndpointSphereIsManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := OnePoint.instIsManifold

/-- The public rational criterion with the native classical geometry
supplied for the marked sphere. -/
theorem rational_thurston_of_nativeGeometry (f : Sphere → Sphere) (A : Finset Sphere)
    (hForward : MapsTo f (A : Set Sphere) A) (hDegree : ¬ Injective f)
    (localDegree : Sphere → ℕ) (hLocal : ∀ x, TauCeti.IsLocalPowerAt f x (localDegree x))
    (hBranch : ∀ x, 1 < localDegree x → f x ∈ A)
    (hPositive : ∃ x, localDegree x = 1 ∧ HasPositiveLocalWinding f x)
    (hOrbifold : ¬ HasOrbifoldSignature2222 f localDegree)
    (geometry : ∀ (B : Finset Sphere) (hex : ¬ IsExceptionalType 0 B.card 0),
      Thurston.TeichM.MarkedThurstonGeometry (A := B)
        (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)) hex) :
    ((∃ F : RatFunc ℂ, IsRationalRealisation F f A) ↔ ¬ HasThurstonObstruction univ A f) ∧
      ∀ F G : RatFunc ℂ, IsRationalRealisation F f A → IsRationalRealisation G f A →
        ∃ C : GL (Fin 2) ℂ, ∀ z : Sphere,
          MeromorphicFunction.ratFuncEquiv G (C • z) = C • MeromorphicFunction.ratFuncEquiv F z := by
  classical
  let hfwd (x : (Thurston.totalSphereLocalMap f).source) (hx : (x : Sphere) ∈ (A : Set Sphere)) :
      (Thurston.totalSphereLocalMap f).map x ∈ A := hForward hx
  have hPositive' : ∃ x, localDegree x = 1 ∧ Thurston.HasPositiveLocalWinding f x := by
    obtain ⟨x, hD, hP⟩ := hPositive
    exact ⟨x, hD, (positiveLocalWinding_iff_native f x).1 hP⟩
  have hNative := Thurston.topological_rational_thurston_of_classical_geometry
    (A := A) (fun x hx => hForward hx) hDegree localDegree hLocal hBranch hPositive'
    (fun h => hOrbifold ((orbifoldSignature2222_iff_native f localDegree).2 h)) hasRelativeSphereQuasiconformalRealisation geometry
  refine ⟨?_, fun F G hF hG => hNative.2
    ((rationalRealisation_iff_native F f A).1 hF) ((rationalRealisation_iff_native G f A).1 hG)⟩
  have hReal : (∃ F : RatFunc ℂ, IsRationalRealisation F f A) ↔
      (∃ F : RatFunc ℂ, Thurston.IsTopologicalRationalRealisation (Thurston.totalSphereLocalMap f) A F) :=
    exists_congr fun F => rationalRealisation_iff_native F f A
  refine hReal.trans (hNative.1.trans ?_)
  obtain ⟨β, G, hEq, hDeg⟩ :=
    Thurston.exists_topological_totalSphere_model (Homeomorph.refl Sphere) localDegree hLocal hDegree
  have hB : G.branchValues ⊆ (A : Set Sphere) := by
    have h := Thurston.branchValues_subset_of_marked_sphere_coordinates
      (α := Homeomorph.refl Sphere) hLocal hBranch (fun x => hEq x)
    simpa using h
  have hSmall : 2 ≤ A.card := by
    simpa using (Thurston.two_le_ncard_branchValues_of_degree G hDeg).trans
      (Set.ncard_le_ncard hB A.finite_toSet)
  let hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  by_cases h2 : A.card = 2
  · exact iff_of_true (Thurston.no_thurstonObstruction_of_two_marks hg h2 hfwd)
      (no_obstruction_sphere_at_most_three_marks f A (by omega) (by omega))
  have hex : ¬ IsExceptionalType 0 A.card 0 :=
    (Thurston.not_isExceptionalType_iff_positive_euler_defect 0 A.card).2 (by omega)
  let Ω : Opens Sphere := ⊤
  have hCont : Continuous (asLocalMap Ω f).map :=
    (continuous_iff_continuousAt.2 (fun x => (hLocal x).continuousAt)).comp continuous_subtype_val
  have hSing : (asLocalMap Ω f).singularValues ⊆ (A : Set Sphere) := by
    change (Thurston.totalSphereLocalMap f).singularValues ⊆ (A : Set Sphere)
    exact (Thurston.total_quasiregular_representative_of_sphere_model rfl A β (Homeomorph.refl Sphere)
      G (by simpa only [Thurston.totalSphereLocalMap_totalize] using hEq) localDegree
      (by simpa only [Thurston.totalSphereLocalMap_totalize] using hLocal)
      (by simpa only [Thurston.totalSphereLocalMap_totalize] using hBranch)
      Thurston.isKQuasiconformal_refl).1
  obtain ⟨p, hp⟩ := Thurston.exists_isHoloDiscCover_punctured
    (X := Thurston.LZBridge.closedRS Sphere) A hg rfl hex
  exact not_congr (@hasThurstonObstruction_iff_native Sphere _ _ _ _ OnePoint.instChartedSpace OnePoint.instIsManifold Ω f A hfwd hCont hSing p hp).symm

end TranscendentalThurston
