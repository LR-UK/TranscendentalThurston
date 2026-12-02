module

public import Thurston.Levy.PlanarCapTurning

@[expose] public section

/-! # Pole counts for a planar disc bounded by a regular vertical leaf -/

open Set Complex LiZhongQC TauCeti
open scoped unitInterval

namespace Thurston

/-- The phase of a nonvanishing loop that stays on the negative real
ray has zero winding. -/
theorem nonzeroLoopDegree_eq_zero_of_negative_real
    (E : C(Circle, {z : ℂ // z ≠ 0}))
    (hE : ∀ z, ∃ r : ℝ, 0 < r ∧ (E z : ℂ) = -(r : ℂ)) :
    nonzeroLoopDegree E = 0 := by
  let d := nonzeroLoopDirection E
  have hdir (z : Circle) : (d z : ℂ) = -1 := by
    obtain ⟨r, hr, he⟩ := hE z
    rw [coe_nonzeroLoopDirection E z, he, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.le, neg_div, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  calc
    _ = Circle.degree (Path.refl (d 1)) := by
      unfold nonzeroLoopDegree
      apply Circle.degree_congr
      intro t
      apply Circle.ext
      change (d (Circle.expLoop t) : ℂ) = (d 1 : ℂ)
      rw [hdir, hdir]
    _ = 0 := Circle.degree_refl _

private theorem neg_card_poles_le_sum_orders (P : Finset ℂ) (ord : ℂ → ℤ)
    (hord : ∀ w ∈ P, -1 ≤ ord w) :
    -(↑(P.filter fun w => ord w < 0).card : ℤ) ≤ ∑ w ∈ P, ord w := by
  classical
  have h (w : ℂ) (hw : w ∈ P) : (if ord w < 0 then (-1 : ℤ) else 0) ≤ ord w := by
    by_cases hp : ord w < 0
    · simpa only [if_pos hp] using hord w hw
    · simpa only [if_neg hp] using le_of_not_gt hp
  calc
    _ = ∑ w ∈ P with ord w < 0, (-1 : ℤ) := by simp
    _ = ∑ w ∈ P, if ord w < 0 then (-1 : ℤ) else 0 := Finset.sum_filter _ _
    _ ≤ _ := Finset.sum_le_sum h

/-- A smooth positively oriented regular vertical boundary of a planar
disc forces at least two poles inside if every pole is at most simple. -/
theorem two_le_number_of_poles_of_planar_vertical_boundary
    {γ : ℝ → ℂ} {f : ℂ → ℂ} {D U : Set ℂ} (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hend : deriv γ 0 = deriv γ 1) (hinj : InjOn γ (Ico 0 1))
    (hD : b2_IsPosBoundary (fun _ : Fin 1 => γ) D)
    (P : Finset ℂ) (ord : ℂ → ℤ) (hP : ∀ w ∈ P, w ∈ D)
    (hoff : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ f w ∧ f w ≠ 0)
    (hmero : ∀ w ∈ P, MeromorphicAt f w)
    (hord : ∀ w ∈ P, meromorphicOrderAt f w = (ord w : WithTop ℤ))
    (hSimple : ∀ w ∈ P, -1 ≤ ord w)
    (q v E : C(Circle, {z : ℂ // z ≠ 0}))
    (hq : ∀ t : I, (q (Circle.expLoop t) : ℂ) = f (γ t))
    (hv : ∀ t : I, (v (Circle.expLoop t) : ℂ) = deriv γ t)
    (hE : ∀ z : Circle, (E z : ℂ) = (q z : ℂ) * (v z : ℂ) ^ 2)
    (hVertical : ∀ z : Circle, ∃ r : ℝ, 0 < r ∧ (E z : ℂ) = -(r : ℂ)) :
    2 ≤ (P.filter fun w => ord w < 0).card := by
  have hdeg := nonzeroLoopDegree_evaluation_eq_two_add_sum_orders_of_planar_cap hU hDU hγ
    hclosed hderiv hend hinj hD P ord hP hoff hmero hord q v E hq hv hE
  rw [nonzeroLoopDegree_eq_zero_of_negative_real E hVertical] at hdeg
  have hcard := neg_card_poles_le_sum_orders P ord hSimple
  omega

end Thurston
