module

public import Thurston.Levy.BorderedQuadraticIndex

@[expose] public section

/-! # The ambient divisor bounds the winding of a placed cap -/

open Set Function Filter Metric Topology LiZhongQC
open scoped ContDiff Manifold Classical
noncomputable section
namespace Thurston

universe u

/-- The actual ambient finite-area differential gives the order bound
for each cap and the disk winding identity used to detect essentiality. -/
theorem exists_divisor_and_order_bounds_for_placed_caps
    {X I : Type u} [Fintype I] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (hIndex : HasBorderedQuadraticIndex X) {g : ℕ} (hg : HasGenus X g)
    {A : Finset X} {K : Set X} (C : CollaredBorderedCore (I := I) A K)
    (P : ∀ i, HolomorphicCapBoundary (K := K) (C.boundary i))
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    (a : puncturedOpens A) {q : puncturedOpens A → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hn : q ≠ 0)
    (u : I → C(Circle, {z : ℂ // z ≠ 0})) (hEval : ∀ i z, (u i z : ℂ) = (P i).tangentValue q z)
    (m : I → ℤ) (hPoleOrder : ∀ i, -1 ≤ m i)
    (hW : ∀ i, nonzeroLoopDegree (u i) = m i + 2) :
    ∃ D : Divisor X,
      (∀ x, D x < 0 → x ∈ A) ∧
      (∀ i, m i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ)) ∧
      ∀ (i : I) (d : ℂ → X), ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) →
        IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
        d '' sphere 0 1 = range (fun z => (C.boundary i z : X)) →
        m i + 2 = 2 + ∑ x ∈ D.support.filter (fun y => y ∈ d '' ball 0 1), D x := by
  let U := puncturedOpens A
  have hU : (U : Set X) = (A : Set X)ᶜ := rfl
  have hf : (U : Set X)ᶜ.Finite := by rw [hU, compl_compl]; exact A.finite_toSet
  obtain ⟨D, hD, hDiv⟩ := exists_divisor_of_finite_area_differential hg A a hU hq hfin hn
  obtain ⟨hComp, hDisk⟩ := hIndex C P a hq D hD (fun x => (extendPuncturedQD_orders a hf hq hfin x).1) u hEval
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x hx
    by_contra! hnot
    have hn := (extendPuncturedQD_orders a hf hq hfin x).2.2 hnot
    rw [← hD x] at hn
    exact (not_lt_of_ge (WithTop.coe_nonneg.1 hn)) hx
  · intro i
    obtain ⟨B, J, χ, -, -, hi, hχ, hFormula⟩ := hComp i
    simp_rw [hW] at hFormula
    have h := cap_order_le_of_bordered_quadratic_index D m i B J hi hχ
      (fun j _ => by linarith [hPoleOrder j]) hFormula hDiv
    linarith
  · intro i d hd hi ho he hf
    rw [← hW i]
    exact hDisk i d hd hi ho he hf

end Thurston

