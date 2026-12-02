module

public import Thurston.Levy.PlanarBoundaryArgumentPrinciple
public import Thurston.Levy.PlanarBoundaryTangent

@[expose] public section

/-! # Tangent-evaluation winding on a planar Jordan cap -/

open Set Topology LiZhongQC TauCeti unitInterval
open scoped Classical

namespace Thurston

/-- For a positively oriented smooth Jordan disc in one planar chart,
the tangent evaluation has winding two plus the signed interior divisor. -/
theorem nonzeroLoopDegree_evaluation_eq_two_add_sum_orders_of_planar_cap
    {γ : ℝ → ℂ} {f : ℂ → ℂ} {D U : Set ℂ} (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hend : deriv γ 0 = deriv γ 1) (hinj : InjOn γ (Ico 0 1))
    (hD : b2_IsPosBoundary (fun _ : Fin 1 => γ) D)
    (P : Finset ℂ) (ord : ℂ → ℤ) (hP : ∀ w ∈ P, w ∈ D)
    (hoff : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ f w ∧ f w ≠ 0)
    (hmero : ∀ w ∈ P, MeromorphicAt f w)
    (hord : ∀ w ∈ P, meromorphicOrderAt f w = (ord w : WithTop ℤ))
    (q v E : C(Circle, {z : ℂ // z ≠ 0}))
    (hq : ∀ t : I, (q (Circle.expLoop t) : ℂ) = f (γ t))
    (hv : ∀ t : I, (v (Circle.expLoop t) : ℂ) = deriv γ t)
    (hE : ∀ z : Circle, (E z : ℂ) = (q z : ℂ) * (v z : ℂ) ^ 2) :
    nonzeroLoopDegree E = 2 + ∑ w ∈ P, ord w := by
  have hfr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ frontier D := by
    rw [hD.2.2.2.2.1]
    exact mem_iUnion.2 ⟨(0 : Fin 1), t, ht, rfl⟩
  have hγU : MapsTo γ (Icc 0 1) U := fun _ ht => hDU (frontier_subset_closure (hfr _ ht))
  have hγoff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ P := fun t ht he => by
    have hh := hfr t ht
    rw [hD.1.frontier_eq] at hh
    exact hh.2 (hP _ he)
  have hWind (w : ℂ) (hw : w ∉ frontier D) :=
    windingNumber_eq_ite_of_positive_planarBoundary hγ hclosed hderiv hend hinj hD hw
  have hnull : Contour.IsNullHomologous γ 0 1 U := Contour.isNullHomologous_iff.2 fun w hw => by
    rw [hWind _ (fun hf => hw (hDU (frontier_subset_closure hf))), ite_eq_right]
    exact fun he => hw (hDU (subset_closure he))
  have hc := nonzeroLoopDegree_eq_weighted_orders_of_planar_boundary hU hγ.contDiffOn hclosed
    hγU P ord hγoff hnull hoff (fun w hw _ => hmero w hw) (fun w hw _ => hord w hw) q hq
  have hsum : (∑ w ∈ P, Contour.windingNumber γ 0 1 w * (ord w : ℂ)) =
      (∑ w ∈ P, (ord w : ℂ)) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hd := hP w hw
    have hnot : w ∉ frontier D := by rw [hD.1.frontier_eq]; exact fun h => h.2 hd
    rw [hWind w hnot, ite_eq_left hd, one_mul]
  rw [hsum, ← Int.cast_sum] at hc
  have hC : nonzeroLoopDegree q = ∑ w ∈ P, ord w := by exact_mod_cast hc
  have ht := nonzeroLoopDegree_eq_one_of_positive_planar_tangent hγ hclosed hderiv hend hinj hD v hv
  rw [nonzeroLoopDegree_eq_add_two_mul_of_tangent_evaluation hE, ht, hC, mul_one, add_comm]

end Thurston
