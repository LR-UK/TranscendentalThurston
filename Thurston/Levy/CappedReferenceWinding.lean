module

public import Thurston.Levy.CapWindingDegree

@[expose] public section

/-! # The bordered index from the divisor of a closed reference differential -/

open scoped BigOperators

namespace Thurston

/-- Cap winding, the divisor sum on the closed filling, and the
bordered argument principle for the quotient give the winding formula
without choosing a tangent frame on the bordered region. The cap
orientations are opposite to the original boundary orientations. -/
theorem sum_boundary_windings_eq_of_capped_reference
    {J : Type*} [Fintype J] [Nonempty J] (g : ℕ)
    (u reference quotient : J → C(Circle, {z : ℂ // z ≠ 0}))
    (regionOrder referenceRegionOrder : ℤ) (referenceCapOrder : J → ℤ)
    (hEvaluation : ∀ j z, (u j z : ℂ) = (reference j z : ℂ) * (quotient j z : ℂ))
    (hQuotient : (∑ j, nonzeroLoopDegree (quotient j)) = regionOrder - referenceRegionOrder)
    (hCaps : ∀ j, nonzeroLoopDegree (reference j) = -(2 + referenceCapOrder j))
    (hClosed : referenceRegionOrder + ∑ j, referenceCapOrder j = 4 * (g : ℤ) - 4) :
    let χ := 2 - 2 * (g : ℤ) - (Fintype.card J : ℤ)
    χ ≤ 1 ∧ (∑ j, nonzeroLoopDegree (u j)) = 2 * χ + regionOrder := by
  intro χ
  have hCount : (0 : ℤ) < (Fintype.card J : ℤ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  refine ⟨by dsimp [χ]; omega, ?_⟩
  have hReferenceSum :
      (∑ j, nonzeroLoopDegree (reference j)) =
        -(2 * (Fintype.card J : ℤ) + ∑ j, referenceCapOrder j) := by
    simp only [hCaps, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ j, (nonzeroLoopDegree (reference j) + nonzeroLoopDegree (quotient j)) :=
      Finset.sum_congr rfl fun j _ => nonzeroLoopDegree_eq_add_of_coe_eq_mul (hEvaluation j)
    _ = _ := by
      rw [Finset.sum_add_distrib, hReferenceSum, hQuotient]
      dsimp [χ]
      omega

end Thurston
