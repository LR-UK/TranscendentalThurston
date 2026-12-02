module

public import Thurston.Teichmuller.ThreeMarkedSphere
public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Topology.ThreeMarkedCurves

@[expose] public section

/-! # The connected criterion in the three-marked sphere case -/

open Set SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- A three-marked sphere admits a holomorphic realisation and has
no essential nonperipheral curves that could form an obstruction. -/
theorem nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks
    (hg : HasGenus S 0) (hA : A.card = 3)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward := by
  apply iff_of_true (nonempty_holomorphicRealisation_of_genus_zero_three_marks hg hA h)
  rintro ⟨ι, F, d, c, -, -, hρ⟩
  letI : Fintype ι := F
  letI : DecidableEq ι := d
  letI : IsEmpty (CurveRep A) := isEmpty_curveRep_of_genus_zero_three_marks hg hA
  have hz : ((thurstonMatrix h.forward c).map (↑) : Matrix ι ι ℂ) = 0 := by
    ext i j
    exact isEmptyElim (c i)
  rw [hz, spectrum.spectralRadius_zero] at hρ
  exact (not_le_of_gt zero_lt_one) hρ

end Thurston
