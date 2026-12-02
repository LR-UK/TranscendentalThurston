module

public import Thurston.Levy.BorderedQuadraticIndex

@[expose] public section

/-! # The disk case of the quadratic boundary index -/

open Set LiZhongQC
open scoped Classical

namespace Thurston

/-- A disk containing at most one simple pole has strictly positive
quadratic tangent index. -/
theorem quadratic_disk_boundary_index_pos
    {X : Type*} (D : Divisor X) (B : Set X) (a : X) (index : ℤ)
    (hSimple : -1 ≤ D a)
    (hNonnegative : ∀ x ∈ B, x ≠ a → 0 ≤ D x)
    (hIndex : index = 2 + ∑ x ∈ D.support.filter (fun y => y ∈ B), D x) :
    0 < index := by
  classical
  let s := D.support.filter (fun y => y ∈ B)
  have hTerm (x : X) (hx : x ∈ s) : (if x = a then (-1 : ℤ) else 0) ≤ D x := by
    by_cases he : x = a
    · simpa [he] using hSimple
    · simpa [he] using hNonnegative x (Finset.mem_filter.mp hx).2 he
  have hSum := Finset.sum_le_sum hTerm
  have hLower : (-1 : ℤ) ≤ ∑ x ∈ s, if x = a then (-1 : ℤ) else 0 := by
    rw [Finset.sum_ite_eq']
    split <;> norm_num
  change index = 2 + ∑ x ∈ s, D x at hIndex
  omega

end Thurston



