module

public import Thurston.Levy.FiniteAreaCompactificationDivisor
public import Thurston.Levy.RationalFilledComponent
public import Thurston.Levy.CapLocalOrder

@[expose] public section

/-! # Finite-area differentials in the rational cap argument -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- The nonzero finite-area differential on the punctured sphere
supplies four distinct cap indices with simple poles. -/
theorem four_le_number_of_finite_area_simple_pole_caps
    {I X : Type*} [Fintype I]
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (hGenus : HasGenus X 0) (b : I → X)
    {U : TopologicalSpace.Opens X} (x₀ : U) [MeasurableSpace U] [BorelSpace U]
    (hU : (U : Set X) = (range b)ᶜ)
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqFin : quadDiffNorm q ≠ ⊤) (hNonzero : q ≠ 0)
    (ordCap : I → ℤ)
    (hOrd : ∀ i, meromorphicOrderAt (extendPuncturedQD x₀ q (b i)) (chartAt ℂ (b i) (b i)) =
      (ordCap i : WithTop ℤ)) :
    4 ≤ (Finset.univ.filter fun i => ordCap i = -1).card := by
  classical
  let B := (Finset.univ : Finset I).image b
  have hB : (B : Set X) = range b := by simp [B]
  have hUB : (U : Set X) = (B : Set X)ᶜ := hU.trans (congrArg Set.compl hB).symm
  have hUfin : (U : Set X)ᶜ.Finite := by rw [hUB, compl_compl]; exact B.finite_toSet
  obtain ⟨Q, hQ, -⟩ := exists_divisor_of_finite_area_differential hGenus B x₀ hUB hq hqFin hNonzero
  have hOrderFinite (y : X) :
      meromorphicOrderAt (extendPuncturedQD x₀ q y) (chartAt ℂ y y) ≠ ⊤ := by
    rw [← hQ y]
    exact WithTop.coe_ne_top
  have hO := extendPuncturedQD_orders x₀ hUfin hq hqFin
  have hPole (y : X) (hy : meromorphicOrderAt (extendPuncturedQD x₀ q y) (chartAt ℂ y y) < 0) :
      y ∈ range b := by
    by_contra hy'
    have hyU : y ∈ U := by
      change y ∈ (U : Set X)
      rw [hU]
      exact hy'
    exact (not_lt_of_ge ((hO y).2.2 hyU)) hy
  exact four_le_number_of_simple_pole_caps hGenus b ordCap (extendPuncturedQD_isDiffFamily x₀ q)
    (fun y => (hO y).1) hOrderFinite (fun y => (hO y).2.1) hPole hOrd

/-- Apply the four-pole contradiction directly to the finite-area
differential on the regular intermediate component. Its meromorphic
orders, simplicity of the poles, and their restriction to the caps
are consequences of compactification. -/
theorem false_of_rational_finite_area_component_and_outward_caps
    {S I X : Type*} [TopologicalSpace S] [Fintype I]
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : S → S} (hf : Continuous f) (e : S → ℕ)
    (hlocal : ∀ x, IsLocalPowerAt f x (e x))
    (A : Finset S) (hForward : MapsTo f (A : Set S) (A : Set S)) {m : ℕ}
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (hGenus : HasGenus X 0) (b : I → X)
    {U : TopologicalSpace.Opens X} (x₀ : U) [MeasurableSpace U] [BorelSpace U]
    (hU : (U : Set X) = (range b)ᶜ)
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqFin : quadDiffNorm q ≠ ⊤) (hNonzero : q ≠ 0)
    (ordCap : I → ℤ)
    (hOrd : ∀ i, meromorphicOrderAt (extendPuncturedQD x₀ q (b i)) (chartAt ℂ (b i) (b i)) =
      (ordCap i : WithTop ℤ))
    (D : I → CentredMarkedCap A)
    (hDisjoint : Pairwise fun i j => Disjoint (D i).disc (D j).disc)
    (V : I → Finset S) (ord ord' : S → ℤ)
    (hV : ∀ i, (V i : Set S) ⊆ (D i).disc)
    (hMark : ∀ i, ∀ x ∈ V i, ord x < 0 → x ∈ A)
    (hTurn : ∀ i, ordCap i + 2 = 2 + ∑ x ∈ V i, ord x)
    (hUpperTurn : ∀ i, ordCap i = -1 → ∀ x : S, ∀ g : C(↥(ball (0 : ℂ) (D i).radius), S),
      (∀ z, f^[m] (g z) = (D i).chart.symm z) →
      g ⟨0, mem_ball_self (zero_lt_one.trans (D i).one_lt_radius)⟩ = x →
      ∃ V' : Finset S, (V' : Set S) ⊆ (D i).inverseDisc g ∧
        (∀ y ∈ V', ord' y < 0 → y ∈ A) ∧ (1 : ℤ) = 2 + ∑ y ∈ V', ord' y) : False := by
  classical
  let P := Finset.univ.filter fun i => ordCap i = -1
  have hP : 4 ≤ P.card := four_le_number_of_finite_area_simple_pole_caps hGenus b x₀ hU hq hqFin hNonzero ordCap hOrd
  have hSimple (i : I) (hi : i ∈ P) : ordCap i = -1 := (Finset.mem_filter.1 hi).2
  refine false_of_four_simple_pole_marked_caps hf e hlocal A hForward hCov hFin hFour P hP D
    (fun i _ j _ hij => hDisjoint hij) V ord ord' (fun i _ => hV i) (fun i _ => hMark i) ?_ ?_
  · intro i hi
    simpa [hSimple i hi] using hTurn i
  · intro i hi
    exact hUpperTurn i (hSimple i hi)

/-- A degree-one lift of a simple-pole cap again has order minus one.
Only equality on a punctured neighborhood is needed, since the
differentials are initially defined on the regular components. -/
theorem is_simple_pole_of_degree_one_cap_coefficient
    {q q' : ℂ → ℂ} (hq : MeromorphicAt q 0)
    (hPole : meromorphicOrderAt q 0 = ((-1 : ℤ) : WithTop ℤ))
    {c : ℂ} (hc : c ≠ 0) (hAlign : q' =ᶠ[𝓝[≠] (0 : ℂ)] fun z => c * q z) :
    meromorphicOrderAt q' 0 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_congr hAlign]
  simpa using meromorphicOrderAt_quadratic_power_pullback hq hPole (d := 1) (by decide) hc

end Thurston
