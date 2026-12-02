module

public import Thurston.Teichmuller.LZExtremal
public import Thurston.Teichmuller.PullbackMap

@[expose] public section

/-! # The three-marked sphere case of the realisation theorem -/

open Set SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

private theorem false_of_admissibleTeichmullerMap_three_marks
    {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {n : ℕ} (hn : n = 3) (F : FiniteTypeStructure Y 0 n 0)
    {e : Y ≃ₜ Z} {q : Y → ℂ → ℂ} {q' : Z → ℂ → ℂ} {k : ℝ}
    (h : IsAdmissibleTeichmullerMap F e q q' k) : False := by
  subst n
  exact s82lc_uniq_03 F h

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The marked Teichmüller space of a sphere with three marks consists
of a single point. A positive distance would furnish a nonzero
admissible quadratic differential in dimension zero. -/
theorem subsingleton_teich_of_genus_zero_three_marks
    (hg : HasGenus S 0) (hA : A.card = 3) : Subsingleton (Teich S (A : Set S)) := by
  have hex : ¬ IsExceptionalType 0 A.card 0 := by simp [IsExceptionalType, hA]
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | h m =>
    induction y using Quotient.inductionOn with
    | h m' =>
      apply Quotient.sound
      apply MarkedStructure.equiv_of_teichDist_eq_zero hg hex
      apply le_antisymm _ (MarkedStructure.teichDist_nonneg m m')
      by_contra! hd
      obtain ⟨c, hc, hiso⟩ := MarkedStructure.exists_extremal hg hex m m'
      obtain ⟨e, k, q, q', -, -, -, hadm, -⟩ :=
        MarkedStructure.extremal_isTeichmullerMap hg hex c hc hiso rfl hd
      exact false_of_admissibleTeichmullerMap_three_marks hA (m.toLZ A hg).X.structure' hadm

/-- The marked pullback on the three-marked sphere has a fixed point,
and hence a holomorphic realisation. -/
theorem nonempty_holomorphicRealisation_of_genus_zero_three_marks
    (hg : HasGenus S 0) (hA : A.card = 3)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) :
    Nonempty (HolomorphicRealisation f (A : Set S)) := by
  letI := subsingleton_teich_of_genus_zero_three_marks hg hA
  exact (Teich.exists_fixed_iff h).1 ⟨Teich.base S (A : Set S), Subsingleton.elim _ _⟩

end Thurston
