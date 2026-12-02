module

public import Thurston.Proof.ChallengeDistanceWitness
public import Thurston.Proof.ChallengeFoliationDimension
public import Thurston.Proof.ChallengeFoliationPairing
public import Thurston.Foliation.NormDualWitness

@[expose] public section

open Set Function Topology LiZhongQC Thurston Thurston.TeichM
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "D" => admissibleQDInterior (LZBridge.baseStructure S A hg)
local notation "R" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "O" => publicMarkedStructure (MarkedStructure.base S)
local notation "Geom" => MeasuredFoliationGeometry surfacePredicates (A : Set S) O

/-- The public measured-foliation assumptions give the native ray data.
The dual witness follows from the compact unit ball and simple tests. -/
def nativeMeasuredFoliationGeometry (G : Geom) (hNorm : HasIntersectionNormBound G)
    (hSim : ∀ m : MarkedStructure S,
      HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m)) (e : D ≃ₗ[ℝ] R) (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    Thurston.TeichM.MeasuredFoliationGeometry hg hex e (baseMarkedPoint A) where
  i := publicNativeIntersection G
  continuous_i := continuous_publicNativeIntersection G hNorm
  zero_right := publicNativeIntersection_zero G hNorm
  simple_right := publicNativeIntersection_weighted G hg hex
  intersection_le_norm_mul := publicNativeIntersection_norm G hNorm hg hex
  exists_dual := exists_foliationNorm_dual_of_simple_evaluation hg hex (publicNativeIntersection G)
    (continuous_publicNativeIntersection G hNorm) (publicNativeIntersection_zero G hNorm)
    (publicNativeIntersection_weighted G hg hex)
  vertical_pair := exists_nativeVerticalPair hg hex G hSim hthree
  disjoint_add := publicNativeIntersection_add G hNorm
  euclideanModel := nativeEuclideanModel_of_hubbardMasur hg hex G e
  vertical := publicVertical hg hex G e
  continuous_vertical := ((publicNativeFoliationEquiv A).continuous.comp
    ((G.hubbardMasur O).choose.continuous.comp (continuous_publicBaseDifferential hg hex e))).continuousOn
  vertical_base := publicVertical_base hg hex G e
  vertical_on_teichMap := publicVertical_norm_on_teichMap hg hex G hSim e

end TranscendentalThurston

