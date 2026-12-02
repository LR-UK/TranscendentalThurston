module

public import LiZhongQC.Ch09.S31_FiniteType

@[expose] public section

/-! # The Euler and cap bounds in nonexceptional marked type -/

open LiZhongQC

namespace Thurston

/-- The library's nonexceptional type at zero boundary agrees with the
negative Euler-characteristic condition in the manuscript. -/
theorem not_isExceptionalType_iff_positive_euler_defect (g p : ℕ) :
    ¬ IsExceptionalType g p 0 ↔ (0 : ℤ) < 2 * g - 2 + p := by
  simp [IsExceptionalType] <;> omega

/-- After excluding the three-marked sphere, both the packing number
and the cap-order bound used in the Levy extraction are positive. -/
theorem finite_type_cap_parameters_pos (g p : ℕ)
    (h : ¬ IsExceptionalType g p 0) (hthree : g ≠ 0 ∨ p ≠ 3) :
    0 < 3 * g + p - 3 ∧ 0 < 4 * g + p - 2 := by
  have hχ := (not_isExceptionalType_iff_positive_euler_defect g p).1 h
  omega

/-- The Euler, marking and boundary counts for the pieces of a cut
surface give the packing bound. Each piece has negative Euler
characteristic after removing its marked points. -/
theorem curve_packing_bound_of_cut_euler_data
    {I : Type*} [Fintype I] (g p n : ℕ) (G B P : I → ℕ)
    (hχ : ∑ i, (2 * (G i : ℤ) - 2 + B i + P i) = 2 * (g : ℤ) - 2 + p)
    (hB : ∑ i, (B i : ℤ) = 2 * (n : ℤ))
    (hP : ∑ i, (P i : ℤ) = p)
    (hpos : ∀ i, (0 : ℤ) < 2 * (G i : ℤ) - 2 + B i + P i) :
    n ≤ 3 * g + p - 3 := by
  have hsum : 0 ≤ ∑ i, (2 * (3 * (G i : ℤ) - 3 + B i + P i)) :=
    Finset.sum_nonneg fun i _ => by
      have := hpos i
      omega
  have hformula :
      (∑ i, (2 * (3 * (G i : ℤ) - 3 + B i + P i))) =
        3 * (∑ i, (2 * (G i : ℤ) - 2 + B i + P i)) - (∑ i, (B i : ℤ)) - (∑ i, (P i : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hformula, hχ, hB, hP] at hsum
  omega

end Thurston
