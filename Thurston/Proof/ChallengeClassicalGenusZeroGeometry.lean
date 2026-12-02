module

public import Thurston.Challenge.ClassicalSphereInputs
public import Thurston.Challenge.SphereStableCompactness
public import Thurston.Proof.ChallengeGenus
public import Thurston.Proof.ChallengeFoliationFiniteNorm
public import Thurston.Modulus.WeightedCurveFiniteness
public import Thurston.Topology.ThreeMarkedCurves

@[expose] public section

open Set LiZhongQC Thurston
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

local instance challengeClassicalGenusZeroGeometrySphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local instance challengeClassicalGenusZeroGeometrySphereIsManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := OnePoint.instIsManifold
local notation "Sphere" => OnePoint ℂ

/-- The upper inequality comes from the intersection inequality for
conformal annuli. -/
private theorem sphere_annulus_modulus_mul_norm_le_one
    (A : Finset Sphere) (X : MarkedSurface surfacePredicates Sphere)
    (α : CurveClass surfacePredicates (A : Set Sphere)) :
    foliationNormSq surfacePredicates X (weightedCurve surfacePredicates 1 α) *
      curveModulus surfacePredicates X α ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : MarkedStructure Sphere, publicMarkedStructure m = X :=
    ⟨nativeMarkedStructure X, publicMarkedStructure_native X⟩
  rw [foliationNormSq_eq_native A m, foliationCoordinates_weighted, curveModulus_eq_native A m]
  exact normSq_weightedCurve_mul_mod_le_one m (curveClassEquiv A α)

/-- Stable compactness for marked spheres and the bound on the number of
disjoint essential classes leave only the stated analytic inputs. -/
theorem SphereAnalyticAssumptions.toClassicalGeometry
    (G : SphereAnalyticAssumptions surfacePredicates) : ClassicalGeometry surfacePredicates Sphere := by
  have hg : HasGenus Sphere 0 := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  have hg' : genus Sphere = 0 := genus_eq_native hg
  refine
    { disjointEssentialCurveBound := fun _ _ h => (h hg').elim
      extremalLength := fun A X α =>
        le_antisymm (sphere_annulus_modulus_mul_norm_le_one A X α) (G.annulusModulusLowerBound A X α)
      stableDegeneration := ?_
      flatGeodesics := ?_
      measuredFoliations := fun A X _ h => G.measuredFoliations A X (by omega) }
  · intro A h
    apply hasStableDegeneration_of_genus_zero surfacePredicates A hg
    unfold HyperbolicMarkedType at h
    omega
  · intro A X h
    by_cases h4 : 4 ≤ A.card
    · exact G.simultaneousVariationApproximation A X h4
    · have h3 : A.card = 3 := by
        unfold HyperbolicMarkedType at h
        omega
      have hEmpty := isEmpty_curveRep_of_genus_zero_three_marks hg h3
      intro q α
      exact (hEmpty.false ((curveClassEquiv A α).out)).elim

end TranscendentalThurston
