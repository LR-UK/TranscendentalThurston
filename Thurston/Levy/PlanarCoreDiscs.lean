module

public import Thurston.Topology.JordanDisc
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import Thurston.Levy.ClosedOutwardCaps
public import Thurston.Levy.CapExteriorNeighbourhood

@[expose] public section

/-! # The outer boundary circle and the inner discs of a planar core -/

open Set Metric Topology Filter Bornology TauCeti

namespace Thurston

/-- Filling a plane ball adds no points. -/
theorem filledHull_complex_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    filledHull (ball c r) = ball c r := by
  have hFront : IsPreconnected (frontier (ball c r)) := by
    rw [frontier_ball c hr.ne']
    have hconn := (sphereCircleHomeomorph c hr).symm.pathConnectedSpace
    exact (isPathConnected_iff_pathConnectedSpace.2 hconn).isConnected.isPreconnected
  apply filledHull_eq_self_of_isPreconnected_frontier isOpen_ball hFront
  intro h
  have hb := (isBounded_ball (x := c) (r := r)).union h
  rw [union_compl_self] at hb
  exact NormedSpace.unbounded_univ ℝ ℂ hb

/-- The planar bordered core has exactly one boundary circle that
encloses it. All other Jordan discs lie on the far side of their
boundary from the core, and are pairwise disjoint, including their
closures. They lie inside any open ball containing the core. -/
theorem planar_core_outer_boundary_and_inner_caps
    {I : Type*} [Finite I] {K : Set ℂ} (C : I → Set ℂ)
    (hK : IsClosed K) (hKne : K.Nonempty)
    (hKconn : IsPreconnected (interior K)) (hKcl : K ⊆ closure (interior K))
    (hJ : ∀ i, IsJordanCurve (C i))
    (hFront : frontier K = ⋃ i, C i)
    (hsep : Pairwise fun i j => Disjoint (C i) (C j))
    (hside : ∀ i x, x ∈ C i → ∃ W ∈ 𝓝 x, IsPreconnected (W \ K))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsub : K ⊆ ball c r) :
    ∃ outer : I, K ⊆ filledHull (C outer) ∧
      (∀ i, K ⊆ filledHull (C i) → i = outer) ∧
      (∀ i, i ≠ outer → Disjoint (filledHull (C i) \ C i) K) ∧
      (∀ i, filledHull (C i) ⊆ ball c r) ∧
      (∀ i j, i ≠ outer → j ≠ outer → i ≠ j →
        Disjoint (filledHull (C i)) (filledHull (C j))) := by
  let D (i : I) := filledHull (C i) \ C i
  have hC (i : I) : C i ⊆ frontier K := by
    rw [hFront]
    exact subset_iUnion C i
  have hCK (i : I) : C i ⊆ K := (hC i).trans hK.frontier_subset
  have hF (i : I) : frontier (D i) = C i := (hJ i).frontier_filledHull_sdiff
  have hDK (i : I) : frontier (D i) ⊆ K := (hF i).trans_subset (hCK i)
  have hCl (i : I) : closure (D i) = filledHull (C i) := (hJ i).closure_filledHull_sdiff
  have hO (i : I) : IsOpen (D i) := by
    rw [show D i = filledHull (C i) \ C i from rfl, ← (hJ i).interior_filledHull]
    exact isOpen_interior
  have hOut (i : I) (hi : ¬ K ⊆ filledHull (C i)) : Disjoint (D i) K :=
    disjoint_outward_cap_of_not_subset_closure (hO i) hKconn hKcl ((hF i).trans_subset (hC i))
      ((hCl i).symm ▸ hi)
  have hBall (i : I) : filledHull (C i) ⊆ ball c r := by
    rw [← filledHull_complex_ball c hr]
    exact filledHull_mono ((hCK i).trans hsub)
  have hExists : ∃ i, K ⊆ filledHull (C i) := by
    by_contra! h
    have hUniv := union_outward_caps_eq_univ K D hK hKne hO hDK (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hFront ▸ hx)
      have hv := union_outward_cap_mem_nhds_of_preconnected_exterior (hO i) (hOut i (h i)) (hDK i)
        ((hF i).symm ▸ hi) (hside i x hi)
      exact mem_of_superset hv (union_subset_union_right K (subset_iUnion D i)))
    have hBound : K ∪ ⋃ i, D i ⊆ ball c r := union_subset hsub
      (iUnion_subset fun i => sdiff_subset.trans (hBall i))
    rw [hUniv] at hBound
    exact NormedSpace.unbounded_univ ℝ ℂ (isBounded_ball.subset hBound)
  obtain ⟨i, hi⟩ := hExists
  have hUnique (j : I) (hj : K ⊆ filledHull (C j)) : j = i := by
    have hEq : filledHull (C j) = filledHull (C i) := subset_antisymm
      ((filledHull_mono ((hCK j).trans hi)).trans_eq (filledHull_filledHull (C i)))
      ((filledHull_mono ((hCK i).trans hj)).trans_eq (filledHull_filledHull (C j)))
    have he : C j = C i := ((hJ j).frontier_filledHull).symm.trans
      ((congrArg frontier hEq).trans (hJ i).frontier_filledHull)
    by_contra hn
    have hd := hsep hn
    obtain ⟨z, hz⟩ := (hJ j).nonempty
    exact Set.disjoint_left.1 hd hz (he ▸ hz)
  have hInner (j : I) (hj : j ≠ i) : Disjoint (D j) K :=
    hOut j (fun h => hj (hUnique j h))
  let J := {j : I // j ≠ i}
  have hDJ : Pairwise fun j k : J => Disjoint (D j) (D k) := by
    apply pairwise_disjoint_outward_caps K (fun j : J => D j) (fun j => hO j)
      (fun j => (hJ j).isConnected_filledHull_sdiff.isPreconnected)
      (fun j => hInner j j.2) (fun j => hDK j)
    · intro j
      rw [hF]
      exact (hJ j).nonempty
    · intro j k hjk
      rw [hF, hF]
      exact hsep (fun he => hjk (Subtype.ext he))
  have hClJ : Pairwise fun j k : J => Disjoint (closure (D j)) (closure (D k)) := by
    apply pairwise_disjoint_closed_outward_caps (fun j : J => hInner j j.2) (fun j => hDK j) hDJ
    intro j k hjk
    rw [hF, hF]
    exact hsep (fun he => hjk (Subtype.ext he))
  refine ⟨i, hi, hUnique, hInner, hBall, fun j k hj hk hjk => ?_⟩
  rw [← hCl j, ← hCl k]
  exact hClJ (show (⟨j, hj⟩ : J) ≠ ⟨k, hk⟩ from fun h => hjk (congrArg Subtype.val h))

end Thurston
