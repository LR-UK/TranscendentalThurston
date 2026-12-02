module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The angle count in the flat Gauss–Bonnet argument -/

open scoped BigOperators

namespace Thurston

/-- The angle deficits of a triangulated flat surface with boundary sum
to twice pi times its Euler characteristic. The incidence count counts
each interior edge twice and each boundary edge once. -/
theorem flat_angle_deficit_sum
    {I B : Type*} [Fintype I] [Fintype B]
    (inner : I → ℝ) (boundary : B → ℝ) (faces innerEdges boundaryEdges : ℕ)
    (χ : ℤ)
    (hinc : (3 : ℝ) * faces = 2 * innerEdges + boundaryEdges)
    (hbdry : boundaryEdges = Fintype.card B)
    (hχ : (Fintype.card I : ℝ) + Fintype.card B - innerEdges - boundaryEdges + faces = χ)
    (hangles : (∑ i, inner i) + (∑ b, boundary b) = (faces : ℝ) * Real.pi) :
    (∑ i, (2 * Real.pi - inner i)) + (∑ b, (Real.pi - boundary b)) = 2 * Real.pi * χ := by
  have he : (boundaryEdges : ℝ) = Fintype.card B := by exact_mod_cast hbdry
  have hcount : (2 : ℝ) * Fintype.card I + Fintype.card B - faces = 2 * χ := by
    linarith
  have hweighted := congrArg (fun t : ℝ => Real.pi * t) hcount
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Two positive corner angles cannot bound an unmarked flat disc with
geodesic sides and nonpositive interior curvature. -/
theorem false_of_flat_bigons_angle_deficit
    {I : Type*} [Fintype I] (inner : I → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hinner : ∀ i, 2 * Real.pi ≤ inner i)
    (hdef : (∑ i, (2 * Real.pi - inner i)) + (Real.pi - a) + (Real.pi - b) =
      2 * Real.pi) : False := by
  have hnonpos : (∑ i, (2 * Real.pi - inner i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => sub_nonpos.2 (hinner i)
  linarith

/-- A flat annulus with geodesic boundary and nonpositive interior
curvature has zero curvature at each interior vertex. -/
theorem inner_angles_eq_of_geodesic_annulus
    {I : Type*} [Fintype I] (inner : I → ℝ)
    (hnonneg : ∀ i, 2 * Real.pi ≤ inner i)
    (hdef : (∑ i, (2 * Real.pi - inner i)) = 0) :
    ∀ i, inner i = 2 * Real.pi := by
  classical
  intro i
  apply le_antisymm _ (hnonneg i)
  have hsum : (∑ j ∈ Finset.univ.erase i, (2 * Real.pi - inner j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => sub_nonpos.2 (hnonneg j)
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => 2 * Real.pi - inner j)
    (Finset.mem_univ i)
  linarith

/-- A regular flat boundary has zero boundary deficit. At most one
simple interior pole contributes at most π, so it cannot account
for the 2π deficit of a disc. -/
theorem false_of_geodesic_disc_with_at_most_one_simple_pole
    {I : Type*} [Fintype I] (inner : I → ℝ) (poles : Finset I)
    (hCard : poles.card ≤ 1)
    (hPole : ∀ i ∈ poles, Real.pi ≤ inner i)
    (hOther : ∀ i ∉ poles, 2 * Real.pi ≤ inner i)
    (hDefect : (∑ i, (2 * Real.pi - inner i)) = 2 * Real.pi) : False := by
  classical
  have hBound : (∑ i, (2 * Real.pi - inner i)) ≤
      ∑ i, (if i ∈ poles then Real.pi else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ poles
    · rw [if_pos hi]
      linarith [hPole i hi]
    · rw [if_neg hi]
      linarith [hOther i hi]
  have hSum : (∑ i, (if i ∈ poles then Real.pi else 0)) = (poles.card : ℝ) * Real.pi := by
    classical
    rw [← Finset.sum_filter]
    simp
  have hCardReal : (poles.card : ℝ) ≤ 1 := by exact_mod_cast hCard
  rw [hSum, hDefect] at hBound
  linarith [mul_le_mul_of_nonneg_right hCardReal Real.pi_pos.le, Real.pi_pos]

end Thurston
