module

public import Thurston.Levy.FiniteAreaCompactificationDivisor

@[expose] public section

/-! # Simple poles of a finite-area differential on a filled sphere -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A nonzero finite-area holomorphic differential on a punctured
sphere has at least four actual simple poles after filling the
punctures. The pole count refers to the given marked set. -/
theorem four_le_simple_poles_of_finite_area_on_sphere
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (hX : HasGenus X 0) (A : Finset X)
    {U : TopologicalSpace.Opens X} (x₀ : U) [MeasurableSpace U] [BorelSpace U]
    (hU : (U : Set X) = (A : Set X)ᶜ)
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hn : q ≠ 0) :
    4 ≤ (A.filter fun a =>
      meromorphicOrderAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a) = ((-1 : ℤ) : WithTop ℤ)).card := by
  classical
  let F := extendPuncturedQD x₀ q
  obtain ⟨Q, hQ, -⟩ := exists_divisor_of_finite_area_differential hX A x₀ hU hq hfin hn
  have hUfin : (U : Set X)ᶜ.Finite := by rw [hU, compl_compl]; exact A.finite_toSet
  have hO := extendPuncturedQD_orders x₀ hUfin hq hfin
  have hM (x : X) : MeromorphicAt (F x) (chartAt ℂ x x) := (hO x).1
  have hne (x : X) : meromorphicOrderAt (F x) (chartAt ℂ x x) ≠ ⊤ := by
    rw [← hQ x]
    exact WithTop.coe_ne_top
  obtain ⟨D, hd, hD⟩ := exists_quadDivisor_degree hX (extendPuncturedQD_isDiffFamily x₀ q) hM hne
  have hDdeg : D.deg = -4 := by norm_num at hd; exact hd
  have hSimple (x : X) : -1 ≤ D x := by
    have he := (hO x).2.1
    rw [← hD x] at he
    exact WithTop.coe_le_coe.mp he
  apply (four_le_number_of_simple_poles D hDdeg hSimple).trans
  apply Finset.card_le_card
  intro x hx
  have hneg := (Finset.mem_filter.1 hx).2
  have hmark : x ∈ A := by
    by_contra hx'
    have hxU : x ∈ U := by
      change x ∈ (U : Set X)
      rw [hU]
      exact hx'
    have hp := (hO x).2.2 hxU
    rw [← hD x] at hp
    exact (not_lt_of_ge (WithTop.coe_le_coe.mp hp)) hneg
  have hval : D x = -1 := by linarith [hSimple x]
  exact Finset.mem_filter.2 ⟨hmark, by rw [← hD x, hval]⟩

end Thurston
