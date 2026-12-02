module

public import Thurston.Proof.ChallengeGenus
public import Thurston.Proof.ChallengeFoliationCoordinates
public import Thurston.Proof.ChallengeStableRayAssembly
public import Thurston.Levy.ClassicalMarkedSurfaceGeometry
public import Thurston.Obstruction.StableDescendantFamily
public import Thurston.Teichmuller.FiniteTypeParameters

@[expose] public section

open Set Filter Function Topology LiZhongQC Thurston
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The public hyperbolic condition is the positive Euler defect. -/
theorem hyperbolicMarkedType_of_native (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) : HyperbolicMarkedType A := by
  have h := (not_isExceptionalType_iff_positive_euler_defect g A.card).1 hex
  unfold HyperbolicMarkedType
  rw [genus_eq_native hg]
  omega

/-- Positive complexity excludes the three-marked sphere among the
nonexceptional type. -/
theorem positiveComplexity_of_native (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    3 < 3 * genus S + A.card := by
  have h := (not_isExceptionalType_iff_positive_euler_defect g A.card).1 hex
  rw [genus_eq_native hg]
  omega

theorem ClassicalGeometry.nativePacking
    (G : ClassicalGeometry surfacePredicates S) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (h : g ≠ 0) :
    CurveClassPackingBound A (3 * g + A.card - 3) := by
  intro n c hc hz
  let e := curveClassEquiv A
  let c' (i : Fin n) := e.symm (c i)
  have hz' : ∀ i j, i ≠ j → geometricIntersection surfacePredicates (c' i) (c' j) = 0 := by
    intro i j hij
    rw [geometricIntersection_eq_native A]
    simpa only [c', e, Equiv.apply_symm_apply] using hz i j hij
  have hnon : genus S ≠ 0 := (genus_eq_native hg).symm ▸ h
  simpa only [genus_eq_native hg] using
    G.disjointEssentialCurveBound A (hyperbolicMarkedType_of_native hg hex) hnon n c' (e.symm.injective.comp hc) hz'

theorem ClassicalGeometry.nativeModulus
    (G : ClassicalGeometry surfacePredicates S) (m : MarkedStructure S) (β : SimpleClass A) :
    normSq m (Thurston.weightedCurve A 1 β) * β.mod m = 1 := by
  let α := (curveClassEquiv A).symm β
  have h := G.extremalLength A (publicMarkedStructure m) α
  rw [foliationNormSq_eq_native A m, foliationCoordinates_weighted, curveModulus_eq_native A m] at h
  simpa only [α, Equiv.apply_symm_apply] using h

theorem ClassicalGeometry.nativeStable
    (G : ClassicalGeometry surfacePredicates S) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) : HasMarkedStableDegeneration A := by
  intro m₀ m
  dsimp only
  intro t _
  exact exists_nativeStableRayCollars (G.stableDegeneration A (hyperbolicMarkedType_of_native hg hex)) m₀ m t

end TranscendentalThurston


