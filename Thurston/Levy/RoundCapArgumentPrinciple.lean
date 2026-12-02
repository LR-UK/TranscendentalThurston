module

public import Thurston.Levy.CapWindingDegree
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Contour.Winding.Number.Degree
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Periodic

@[expose] public section

/-! # Divisor winding along a round cap boundary -/

open Set Metric Complex Topology TauCeti
open scoped Interval

noncomputable section
namespace Thurston

private theorem windingNumber_circleMap_one_turn {c w : ℂ} {r : ℝ}
    (havoid : ∀ t, circleMap c r t ≠ w) :
    Contour.windingNumber (circleMap c r) (-Real.pi) Real.pi w =
      Contour.windingNumber (circleMap c r) 0 (2 * Real.pi) w := by
  have h := Contour.windingNumber_add_mul_eq_of_periodic (contDiff_circleMap c r)
    (periodic_circleMap c r) havoid (1 : ℤ) (-Real.pi) 0
  simpa only [Int.cast_one, one_mul, zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    using h

/-- The coefficient loop on a positively oriented round cap boundary winds
by the signed sum of orders of the interior divisor. -/
theorem nonzeroLoopDegree_eq_sum_orders_of_round_boundary
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisc : closedBall c r ⊆ U) (P : Finset ℂ) (ord : ℂ → ℤ)
    (hP : ∀ w ∈ P, w ∈ ball c r)
    (hoff : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ f w ∧ f w ≠ 0)
    (hmero : ∀ w ∈ P, MeromorphicAt f w)
    (hord : ∀ w ∈ P, meromorphicOrderAt f w = (ord w : WithTop ℤ))
    (γ : C(Circle, {z : ℂ // z ≠ 0}))
    (hγ : ∀ t : Circle, (γ t : ℂ) = f (c + (r : ℂ) * t)) :
    nonzeroLoopDegree γ = ∑ w ∈ P, ord w := by
  have hmem (t : ℝ) : circleMap c r t ∈ closedBall c r :=
    circleMap_mem_closedBall c hr.le t
  have hskip (t : ℝ) : circleMap c r t ∉ P := by
    intro h
    exact circleMap_ne_mem_ball (hP _ h) t rfl
  have hclosed : circleMap c r (-Real.pi) = circleMap c r Real.pi := by
    have h := periodic_circleMap c r (-Real.pi)
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, eq_comm] at h
  have hnull : Contour.IsNullHomologous (circleMap c r) (-Real.pi) Real.pi U := by
    apply Contour.isNullHomologous_iff.2
    intro w hw
    have hdist : r < dist w c := lt_of_not_ge fun he => hw (hdisc (mem_closedBall.2 he))
    have havoid (t : ℝ) : circleMap c r t ≠ w :=
      fun he => (not_le_of_gt hdist) (mem_closedBall.1 (he ▸ hmem t))
    rw [windingNumber_circleMap_one_turn havoid]
    exact Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le hdist
  have hmer := argumentPrinciple_windingNumber hU hoff (fun z hz _ => hmero z hz)
    (fun z hz _ => hord z hz)
    (IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap c r).contDiffOn)
    (fun t _ => hdisc (hmem t)) hclosed (fun t _ => hskip t) hnull
  have hcount (w : ℂ) (hw : w ∈ P) :
      Contour.windingNumber (circleMap c r) (-Real.pi) Real.pi w = 1 := by
    rw [windingNumber_circleMap_one_turn (circleMap_ne_mem_ball (hP w hw))]
    exact Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.1 (hP w hw))
  have hfd : ContDiff ℝ 1 (f ∘ circleMap c r) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have ha : AnalyticAt ℝ f (circleMap c r t) :=
      (hoff _ (hdisc (hmem t)) (hskip t)).1.restrictScalars
    exact ha.contDiffAt.comp t (contDiff_circleMap c r).contDiffAt
  have hwind := Contour.windingNumber_comp_circleMap_eq_degree_toBasedLoop hfd
    (nonzeroLoopDirection γ) (fun t => by rw [coe_nonzeroLoopDirection, hγ])
  have hdeg : nonzeroLoopDegree γ = Circle.degree (nonzeroLoopDirection γ).toBasedLoop := by
    unfold nonzeroLoopDegree
    exact Circle.degree_congr _ _ (fun t => by
      simp [ContinuousMap.toBasedLoop_apply, Circle.expLoop_apply, unitToCircle_apply])
  have hsum : (∑ w ∈ P, Contour.windingNumber (circleMap c r) (-Real.pi) Real.pi w * (ord w : ℂ)) =
      ∑ w ∈ P, (ord w : ℂ) :=
    Finset.sum_congr rfl (fun w hw => by rw [hcount w hw, one_mul])
  rw [hsum, hwind, ← hdeg, ← Int.cast_sum] at hmer
  exact_mod_cast hmer

/-- Evaluating a quadratic differential on the counterclockwise
tangent of a round cap adds two to the signed divisor winding. -/
theorem nonzeroLoopDegree_evaluation_eq_two_add_sum_orders_of_round_boundary
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisc : closedBall c r ⊆ U) (P : Finset ℂ) (ord : ℂ → ℤ)
    (hP : ∀ w ∈ P, w ∈ ball c r)
    (hoff : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ f w ∧ f w ≠ 0)
    (hmero : ∀ w ∈ P, MeromorphicAt f w)
    (hord : ∀ w ∈ P, meromorphicOrderAt f w = (ord w : WithTop ℤ))
    (γ Γ : C(Circle, {z : ℂ // z ≠ 0}))
    (hγ : ∀ t : Circle, (γ t : ℂ) = f (c + (r : ℂ) * t))
    (hΓ : ∀ t : Circle, (Γ t : ℂ) = (γ t : ℂ) * (Complex.I * (r : ℂ) * (t : ℂ)) ^ 2) :
    nonzeroLoopDegree Γ = 2 + ∑ w ∈ P, ord w := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let T (t : Circle) : ℂ := Complex.I * (r : ℂ) * (t : ℂ)
  have hT : Continuous T := continuous_const.mul continuous_subtype_val
  let V : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨T t, mul_ne_zero (mul_ne_zero Complex.I_ne_zero hr₀) (Circle.coe_ne_zero t)⟩,
      hT.subtype_mk _⟩
  have hV : nonzeroLoopDegree V = 1 := by
    apply nonzeroLoopDegree_eq_of_coe_eq_mul_zpow (mul_ne_zero Complex.I_ne_zero hr₀)
    intro t
    change T t = Complex.I * (r : ℂ) * (t : ℂ) ^ (1 : ℤ)
    rw [zpow_one]
  have he := nonzeroLoopDegree_eq_add_two_mul_of_tangent_evaluation (v := V) hΓ
  rw [hV, nonzeroLoopDegree_eq_sum_orders_of_round_boundary hU hr hdisc P ord hP hoff hmero hord γ hγ,
    mul_one, add_comm] at he
  exact he

end Thurston

