module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Simple poles persist at unramified preimages -/

open Set Filter Function
open scoped Topology

namespace Thurston

/-- Pulling back a simple pole of a quadratic differential by an
unramified holomorphic germ leaves a simple pole. Multiplication by the
positive factor from a proportionality of differentials has the same effect
as any other nonzero constant. -/
theorem meromorphicOrderAt_quadratic_pullback_unramified
    {q g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) (hd : deriv g x ≠ 0)
    (hq : meromorphicOrderAt q (g x) = ((-1 : ℤ) : WithTop ℤ))
    {b : ℂ} (hb : b ≠ 0) :
    meromorphicOrderAt (fun z => b * (q (g z) * deriv g z ^ 2)) x = ((-1 : ℤ) : WithTop ℤ) := by
  let P : ℂ → ℂ := fun z => b * deriv g z ^ 2
  have hP : AnalyticAt ℂ P x := analyticAt_const.mul (hg.deriv.pow 2)
  have hP₀ : P x ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 hd)
  have heq : (fun z => b * (q (g z) * deriv g z ^ 2)) = P * (q ∘ g) := by
    funext z
    simp only [P, Pi.mul_apply, Function.comp_apply]
    ring
  rw [heq, meromorphicOrderAt_mul_of_ne_zero hP hP₀,
    meromorphicOrderAt_comp_of_deriv_ne_zero hg hd, hq]

/-- A holomorphic source coefficient cannot agree on a punctured
neighbourhood with a nonzero unramified pullback of a simple pole. -/
theorem not_analyticAt_of_quadratic_pullback_unramified
    {η q g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) (hd : deriv g x ≠ 0)
    (hq : meromorphicOrderAt q (g x) = ((-1 : ℤ) : WithTop ℤ))
    {b : ℂ} (hb : b ≠ 0)
    (he : η =ᶠ[𝓝[≠] x] fun z => b * (q (g z) * deriv g z ^ 2)) :
    ¬ AnalyticAt ℂ η x := by
  intro hη
  have hord := hη.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_quadratic_pullback_unramified hg hd hq hb] at hord
  change ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) at hord
  have hbad : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.1 hord
  norm_num at hbad

end Thurston
