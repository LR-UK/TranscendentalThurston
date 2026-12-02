module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Levy.CapWindingDegree
public import Thurston.Levy.FiniteAreaCompactificationDivisor

@[expose] public section

/-! # Classical boundary index data on a bordered Riemann surface -/

open Set Function Filter Metric Topology LiZhongQC
open scoped ContDiff Manifold Classical
noncomputable section
namespace Thurston

universe u

/-- A holomorphic collar with its inner side in the complementary
region fixes the boundary orientation for the argument principle. -/
structure HolomorphicCapBoundary
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {A : Finset X} {K : Set X} (γ : C(Circle, puncturedOpens A)) where
  radius : ℝ
  radius_pos : 0 < radius
  dom : Set ℂ
  open_dom : IsOpen dom
  circle_mem : ∀ z : Circle, (radius : ℂ) * (z : ℂ) ∈ dom
  chart : ℂ → puncturedOpens A
  holomorphic : ∀ z ∈ dom, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chart z
  injective : InjOn chart dom
  boundary : ∀ z : Circle, γ z = chart ((radius : ℂ) * (z : ℂ))
  outside : ∀ z ∈ dom, ‖z‖ < radius → (chart z : X) ∉ K
  inside : ∀ z ∈ dom, radius < ‖z‖ → (chart z : X) ∈ interior K

/-- Tangent evaluation in the positive round parameter. -/
def HolomorphicCapBoundary.tangentValue
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {A : Finset X} {K : Set X} {γ : C(Circle, puncturedOpens A)}
    (C : HolomorphicCapBoundary (K := K) γ) (q : puncturedOpens A → ℂ → ℂ) (z : Circle) : ℂ :=
  let w := (C.radius : ℂ) * (z : ℂ)
  pbQD q C.chart w w * (Complex.I * w) ^ 2

/-- The argument principle for a meromorphic quadratic differential
and the tangent turning theorem for a compact oriented bordered
surface. The two outputs give the index sum on a complementary
component and its disk specialization. -/
def HasBorderedQuadraticIndex
    (X : Type u) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] : Prop :=
  ∀ {I : Type u} [Fintype I] {A : Finset X} {K : Set X}
    (C : CollaredBorderedCore (I := I) A K) (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i))
    (a : puncturedOpens A) {q : puncturedOpens A → ℂ → ℂ} (_ : IsHolQuadDiff q)
    (D : Divisor X)
    (_ : ∀ x, (D x : WithTop ℤ) = meromorphicOrderAt (extendPuncturedQD a q x) (chartAt ℂ x x))
    (_ : ∀ x, MeromorphicAt (extendPuncturedQD a q x) (chartAt ℂ x x))
    (u : I → C(Circle, {z : ℂ // z ≠ 0})) (_ : ∀ i z, (u i z : ℂ) = (P i).tangentValue q z),
    (∀ i, ∃ B : Set X, ∃ J : Finset I, ∃ χ : ℤ,
      (∃ x ∈ Kᶜ, B = connectedComponentIn Kᶜ x) ∧
      J = Finset.univ.filter (fun j => range (fun t => (C.boundary j t : X)) ⊆ frontier B) ∧
      i ∈ J ∧ χ ≤ 1 ∧
      ∑ j ∈ J, nonzeroLoopDegree (u j) = 2 * χ + ∑ x ∈ D.support.filter (fun y => y ∈ B), D x) ∧
    (∀ (i : I) (d : ℂ → X), ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) →
      IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
      d '' sphere 0 1 = range (fun z => (C.boundary i z : X)) →
      nonzeroLoopDegree (u i) = 2 + ∑ x ∈ D.support.filter (fun y => y ∈ d '' ball 0 1), D x)

/-- The bordered-surface index and a global bound on positive divisor
orders give a bound on the order at each placed cap. -/
theorem cap_order_le_of_bordered_quadratic_index
    {I X : Type*} [DecidableEq I] (D : Divisor X) (m : I → ℤ) (i : I)
    (B : Set X) (J : Finset I) {χ C : ℤ} (hi : i ∈ J) (hχ : χ ≤ 1)
    (hPos : ∀ j ∈ J, 1 ≤ m j + 2)
    (hSum : (∑ j ∈ J, (m j + 2)) = 2 * χ + ∑ x ∈ D.support.filter (fun x => x ∈ B), D x)
    (hDiv : (∑ x ∈ D.support, max (D x) 0) ≤ C) :
    m i + 2 ≤ C + 2 := by
  classical
  have hB : (∑ x ∈ D.support.filter (fun x => x ∈ B), D x) ≤
      ∑ x ∈ D.support, max (D x) 0 := by
    calc
      _ ≤ ∑ x ∈ D.support.filter (fun x => x ∈ B), max (D x) 0 :=
        Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => le_max_right _ _)
  have hi' : m i + 2 ≤ ∑ j ∈ J, (m j + 2) := Finset.single_le_sum (f := fun j => m j + 2)
    (fun j hj => (show (0 : ℤ) ≤ 1 by decide).trans (hPos j hj)) hi
  linarith

end Thurston

