module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

/-! # The degree of a closed lift (stage 1)

Let `p : E → X` be a covering, `γ` a loop at `x` (an element of `π₁(X, x)`), and `e` a point of
the fibre over `x`. Lifting `γ, γ², γ³, …` from `e` gives a closed lift exactly when the lift of
some power `γ^k` returns to `e`. The **degree of the closed lift** through `e` is the least such
`k`. It is the period of `e` under the monodromy permutation of `γ`, and so the length of the
cycle of the monodromy through `e` (blueprint stage 1: "give a closed finite lift its actual
degree, identified with a cyclic monodromy orbit").

* `closedLiftDegree`: the minimal period of `e` under the monodromy of `γ`.
* `monodromy_pow_eq_self_iff`: the lift of `γ^k` from `e` closes iff the degree divides `k`.
* `closedLiftDegree_pos`: over a finite fibre every lift closes, with degree `≥ 1`.
* `closedLiftDegree_le_card`: the degree is at most the number of sheets.
-/

open Function

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (cov : IsCoveringMap p) {x : X}

/-- The degree of the closed lift of `γ` through `e`. It is `0` if no power of `γ` lifts to a
closed loop. -/
noncomputable def closedLiftDegree (γ : FundamentalGroup X x) (e : p ⁻¹' {x}) : ℕ :=
  minimalPeriod (cov.monodromyPerm x γ) e

theorem monodromyPerm_pow_apply (γ : FundamentalGroup X x) (k : ℕ) (e : p ⁻¹' {x}) :
    cov.monodromyPerm x (γ ^ k) e = (cov.monodromyPerm x γ)^[k] e := by
  rw [map_pow, Equiv.Perm.coe_pow]

/-- **The lift of `γ^k` from `e` closes iff the degree divides `k`.** -/
theorem monodromy_pow_eq_self_iff (γ : FundamentalGroup X x) (k : ℕ) (e : p ⁻¹' {x}) :
    cov.monodromyPerm x (γ ^ k) e = e ↔ cov.closedLiftDegree γ e ∣ k := by
  rw [monodromyPerm_pow_apply]
  exact isPeriodicPt_iff_minimalPeriod_dvd

/-- The lift of `γ` raised to its degree closes. -/
theorem monodromy_pow_closedLiftDegree (γ : FundamentalGroup X x) (e : p ⁻¹' {x}) :
    cov.monodromyPerm x (γ ^ cov.closedLiftDegree γ e) e = e :=
  (cov.monodromy_pow_eq_self_iff γ _ e).2 dvd_rfl

/-- Over a finite fibre every lift eventually closes, so the degree is positive. -/
theorem closedLiftDegree_pos [Finite (p ⁻¹' {x})] (γ : FundamentalGroup X x)
    (e : p ⁻¹' {x}) : 0 < cov.closedLiftDegree γ e := by
  refine minimalPeriod_pos_of_mem_periodicPts ⟨orderOf (cov.monodromyPerm x γ),
    orderOf_pos _, ?_⟩
  show (cov.monodromyPerm x γ)^[orderOf (cov.monodromyPerm x γ)] e = e
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- The degree of a closed lift is at most the number of sheets. -/
theorem closedLiftDegree_le_card [Fintype (p ⁻¹' {x})] (γ : FundamentalGroup X x)
    (e : p ⁻¹' {x}) : cov.closedLiftDegree γ e ≤ Fintype.card (p ⁻¹' {x}) := by
  -- the points `σ^[i] e`, `i < degree`, are distinct
  set σ := cov.monodromyPerm x γ
  set n := cov.closedLiftDegree γ e
  have hinj : Set.InjOn (fun i : ℕ => σ^[i] e) (Set.Iio n) := by
    intro i hi j hj hij
    exact iterate_injOn_Iio_minimalPeriod hi hj hij
  have := Finset.card_le_card_of_injOn (fun i : ℕ => σ^[i] e) (s := Finset.range n)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun i hi j hj h => hinj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)
  simpa using this

end IsCoveringMap
