module

public import Thurston.Proof.ChallengeHubbardMasurNormContinuity
public import Thurston.Proof.ChallengeFoliationFiniteNorm

@[expose] public section

open Set Function Topology Thurston Thurston.TeichM LiZhongQC
open scoped ENNReal Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ}

local notation "P" => surfacePredicates
local notation "O" => publicMarkedStructure (MarkedStructure.base S)

/-- A unit Hubbard–Masur foliation on a positive-complexity surface
gives a simple class in its intersection-coordinate index set. -/
theorem nonempty_curveClass_of_hubbardMasur
    (G : MeasuredFoliationGeometry P (A : Set S) O) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    Nonempty (CurveClass P (A : Set S)) := by
  obtain ⟨e, o, ray, init, -, -, -, hN, -, -, hOnto, -⟩ :=
    exists_continuous_unitArea_geodesic_rays hg hex hthree
  obtain ⟨q, -⟩ := hOnto o
  let F := publicVertical hg hex G e (init q)
  have hF : Real.sqrt (normSq (MarkedStructure.base S) F.1).toReal = 1 :=
    publicVertical_base hg hex G e _ (hN q)
  by_contra! hEmpty
  letI : IsEmpty (SimpleClass A) := ⟨fun α => hEmpty.false ((curveClassEquiv A).symm α)⟩
  simp [normSq] at hF

/-- On a nonexceptional marked type with positive complexity,
the intersection upper bound is a consequence of the other classical fields. -/
theorem intersection_norm_bound_of_classical_weighted_data
    (G : MeasuredFoliationGeometry P (A : Set S) O) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3))
    (hDual : ∀ (X : MarkedSurface P S) (α : CurveClass P (A : Set S)),
      foliationNormSq P X (weightedCurve P 1 α) * curveModulus P X α = 1)
    (X : MarkedSurface P S) (F H : MeasuredFoliation P O (A : Set S)) :
    G.intersection F H ^ 2 ≤ foliationNormSq P X F.1 * foliationNormSq P X H.1 := by
  obtain ⟨m, rfl⟩ : ∃ m : MarkedStructure S, publicMarkedStructure m = X :=
    ⟨nativeMarkedStructure X, publicMarkedStructure_native X⟩
  have hMod (α : CurveClass P (A : Set S)) :
      curveModulus P (publicMarkedStructure m) α ∈ Ioo 0 ⊤ := by
    rw [curveModulus_eq_native]
    exact (curveClassEquiv A α).mod_mem_Ioo hg hex m
  exact intersection_norm_bound_of_continuous_sq G (publicMarkedStructure m)
    (nonempty_curveClass_of_hubbardMasur G hg hex hthree) hMod (hDual _)
    (continuous_foliationNormSq_of_hubbardMasur G m hg hex) F H
    (foliationNormSq_ne_top_of_markings A O _ F)

end TranscendentalThurston
