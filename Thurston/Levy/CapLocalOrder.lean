module

public import LiZhongQC.Lemmas.HurwitzProofChain

@[expose] public section

/-! # Quadratic differential orders under the local branched covering -/

open LiZhongQC

namespace Thurston

/-- The order plus two of a meromorphic quadratic differential is multiplied by the
local covering degree. A nonzero constant multiple has the same order. -/
theorem meromorphicOrderAt_quadratic_power_pullback
    {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {m : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ))
    {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) :
    meromorphicOrderAt (fun z : ℂ => c * (q (z ^ d) * deriv (fun w : ℂ => w ^ d) z ^ 2)) 0 =
      ((d : ℤ) * (m + 2) - 2 : ℤ) := by
  have hdq : MeromorphicAt (fun z : ℂ => q (z ^ d)) 0 := by
    have ht : MeromorphicAt q ((0 : ℂ) ^ d) := by rwa [zero_pow hd.ne']
    exact ht.comp_analyticAt (𝕜 := ℂ) (g := fun z : ℂ => z ^ d) (x := (0 : ℂ)) (show AnalyticAt ℂ (fun z : ℂ => z ^ d) 0 by fun_prop)
  let D : ℂ → ℂ := fun z => (d : ℂ) * z ^ (d - 1)
  have hD : AnalyticAt ℂ D 0 := by dsimp [D]; fun_prop
  have hderiv (z : ℂ) : deriv (fun w : ℂ => w ^ d) z = D z := (hasDerivAt_pow d z).deriv
  have h₁ := meromorphicOrderAt_mul_of_ne_zero
    (f := fun z : ℂ => q (z ^ d) * D z ^ 2)
    (show AnalyticAt ℂ (fun _ : ℂ => c) 0 from analyticAt_const) hc
  simp_rw [hderiv]
  change meromorphicOrderAt ((fun _ : ℂ => c) * ((fun z : ℂ => q (z ^ d)) * D ^ 2)) 0 = _
  change meromorphicOrderAt ((fun _ : ℂ => c) * ((fun z => q (z ^ d)) * D ^ 2)) 0 =
    meromorphicOrderAt ((fun z => q (z ^ d)) * D ^ 2) 0 at h₁
  rw [h₁, meromorphicOrderAt_mul hdq (hD.pow 2).meromorphicAt,
    meromorphicOrderAt_pow hD.meromorphicAt, h77d_power_comp_order hq d hd.ne', hm,
    (show meromorphicOrderAt D 0 = _ from h77d_power_derivative_order d hd.ne')]
  have he : ((d - 1 : ℕ) : WithTop ℤ) = (((d : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_natCast, Nat.cast_sub (show 1 ≤ d from hd), Nat.cast_one]
  rw [he, ← WithTop.coe_natCast 2]
  push_cast
  exact congrArg ((↑) : ℤ → WithTop ℤ) (by ring)

end Thurston

