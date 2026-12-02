module

public import Thurston.Proof.ChallengeClassicalBridge
public import Thurston.Proof.ChallengeFoliationReal
public import Thurston.Proof.ChallengeFoliationFiniteNorm
public import Thurston.Proof.ChallengeTeichDistance
public import Thurston.Foliation.MarkedRayAssembly

@[expose] public section

open Set Function Topology Thurston Thurston.TeichM LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

local notation "PBase" => publicMarkedStructure (MarkedStructure.base S)

local notation "PGeom" => MeasuredFoliationGeometry surfacePredicates (A : Set S) PBase

def publicNativeIntersection (G : PGeom) (F H : FiniteMF (baseMarkedPoint A)) : ℝ :=
  (G.intersection ((publicNativeFoliationEquiv A).symm F) ((publicNativeFoliationEquiv A).symm H)).toReal

theorem continuous_publicNativeIntersection (G : PGeom) (hNorm : HasIntersectionNormBound G) :
    Continuous fun p : FiniteMF (baseMarkedPoint A) × FiniteMF (baseMarkedPoint A) =>
      publicNativeIntersection G p.1 p.2 :=
  (G.continuous_realIntersection hNorm).comp
    (((publicNativeFoliationEquiv A).symm.continuous.comp continuous_fst).prodMk ((publicNativeFoliationEquiv A).symm.continuous.comp continuous_snd))

private theorem publicNativeNormSq (m : MarkedStructure S) (F : publicFoliations A) :
    normSq m ((publicNativeFoliationEquiv A) F).1 = foliationNormSq surfacePredicates (publicMarkedStructure m) F.1 :=
  (foliationNormSq_eq_native A m F.1).symm

theorem publicNativeIntersection_zero (G : PGeom) (hNorm : HasIntersectionNormBound G) (F : FiniteMF (baseMarkedPoint A)) :
    publicNativeIntersection G F (FiniteMF.zero (baseMarkedPoint A)) = 0 := by
  let H := (publicNativeFoliationEquiv A).symm (FiniteMF.zero (baseMarkedPoint A))
  have hF : (publicNativeFoliationEquiv A) H = FiniteMF.zero (baseMarkedPoint A) := (publicNativeFoliationEquiv A).apply_symm_apply _
  have hZero : foliationNormSq surfacePredicates PBase H.1 = 0 := by
    rw [← publicNativeNormSq (MarkedStructure.base S) H, hF]
    simp [normSq, FiniteMF.zero]
  have hi := hNorm PBase ((publicNativeFoliationEquiv A).symm F) H
  rw [hZero, mul_zero, le_zero_iff] at hi
  change (G.intersection ((publicNativeFoliationEquiv A).symm F) H).toReal = 0
  have h := eq_zero_of_pow_eq_zero hi
  rw [h, ENNReal.toReal_zero]

theorem publicNativeIntersection_weighted (G : PGeom) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (F : FiniteMF (baseMarkedPoint A))
    (w : ℝ≥0) (β : SimpleClass A) :
    publicNativeIntersection G F (FiniteMF.weighted
      (teichNormSq_weightedCurve_ne_top hg hex (baseMarkedPoint A)) w β) =
      (w : ℝ) * (F.1 β).toReal := by
  let α := (curveClassEquiv A).symm β
  obtain ⟨H, hH, hEvaluation⟩ := G.weighted w α
  have hWeight : (publicNativeFoliationEquiv A) H = FiniteMF.weighted
      (teichNormSq_weightedCurve_ne_top hg hex (baseMarkedPoint A)) w β := by
    apply Subtype.ext
    change foliationCoordinates A H.1 = Thurston.weightedCurve A w β
    rw [hH, foliationCoordinates_weighted, Equiv.apply_symm_apply]
  rw [← hWeight]
  unfold publicNativeIntersection
  rw [(publicNativeFoliationEquiv A).symm_apply_apply, hEvaluation, ENNReal.toReal_mul, ENNReal.coe_toReal]
  congr 1
  have hF := foliationCoordinates_apply A ((publicNativeFoliationEquiv A).symm F).1 α
  have he : curveClassEquiv A α = β := (curveClassEquiv A).apply_symm_apply _
  rw [he] at hF
  change ((publicNativeFoliationEquiv A) ((publicNativeFoliationEquiv A).symm F)).1 β = _ at hF
  rw [(publicNativeFoliationEquiv A).apply_symm_apply] at hF
  rw [hF]

theorem publicNativeIntersection_norm (G : PGeom) (hNorm : HasIntersectionNormBound G) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (x : TeichM S A hg hex)
    (F H : FiniteMF (baseMarkedPoint A)) :
    publicNativeIntersection G F H ≤ foliationNorm hg hex x F * foliationNorm hg hex x H := by
  induction x using Quotient.inductionOn with
  | h m =>
    have h := G.realIntersection_le_norms hNorm (publicMarkedStructure m) (foliationNormSq_ne_top_of_markings A PBase (publicMarkedStructure m)) ((publicNativeFoliationEquiv A).symm F) ((publicNativeFoliationEquiv A).symm H)
    rw [← publicNativeNormSq m ((publicNativeFoliationEquiv A).symm F), ← publicNativeNormSq m ((publicNativeFoliationEquiv A).symm H),
      (publicNativeFoliationEquiv A).apply_symm_apply, (publicNativeFoliationEquiv A).apply_symm_apply] at h
    exact h

theorem publicNativeIntersection_add (G : PGeom) (hNorm : HasIntersectionNormBound G) (F H : FiniteMF (baseMarkedPoint A))
    (h : publicNativeIntersection G F H = 0) :
    ∃ K : FiniteMF (baseMarkedPoint A), ∀ J, publicNativeIntersection G K J =
      publicNativeIntersection G F J + publicNativeIntersection G H J := by
  have hTop := G.intersection_ne_top hNorm ((publicNativeFoliationEquiv A).symm F) ((publicNativeFoliationEquiv A).symm H)
  have hZ : G.intersection ((publicNativeFoliationEquiv A).symm F) ((publicNativeFoliationEquiv A).symm H) = 0 := by
    rw [← ENNReal.ofReal_toReal hTop]
    change ENNReal.ofReal (publicNativeIntersection G F H) = 0
    simp only [h, ENNReal.ofReal_zero]
  obtain ⟨K, hK⟩ := G.compatible_sum ((publicNativeFoliationEquiv A).symm F) ((publicNativeFoliationEquiv A).symm H) hZ
  refine ⟨(publicNativeFoliationEquiv A) K, fun J => ?_⟩
  unfold publicNativeIntersection
  rw [(publicNativeFoliationEquiv A).symm_apply_apply, hK, ENNReal.toReal_add (G.intersection_ne_top hNorm _ _) (G.intersection_ne_top hNorm _ _)]

end TranscendentalThurston



