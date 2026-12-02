module

public import Thurston.Levy.RationalMarkedCapContradiction
public import Thurston.Levy.CapPoleCount

@[expose] public section

/-! # From the filled sphere differential to the rational cap contradiction -/

open Set Function Metric Topology LiZhongQC TauCeti
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The bordered component at the intermediate level cannot have
one-mark outward discs at every cap if the filled component is a sphere.
Its nonzero integrable differential supplies the four distinguished
simple poles. The only analytic placement inputs are the two divisor
identities, one on the cap and one on its lifted boundary. -/
theorem false_of_rational_filled_sphere_and_outward_caps
    {S I X : Type*} [TopologicalSpace S] [Fintype I]
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {f : S → S} (hf : Continuous f) (e : S → ℕ)
    (hlocal : ∀ x, IsLocalPowerAt f x (e x))
    (A : Finset S) (hForward : MapsTo f (A : Set S) (A : Set S)) {m : ℕ}
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (hGenus : HasGenus X 0) (b : I → X) (ordCap : I → ℤ)
    {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    (hqm : ∀ y, MeromorphicAt (q y) (chartAt ℂ y y))
    (hqf : ∀ y, meromorphicOrderAt (q y) (chartAt ℂ y y) ≠ ⊤)
    (hSimple : ∀ y, -1 ≤ meromorphicOrderAt (q y) (chartAt ℂ y y))
    (hPoles : ∀ y, meromorphicOrderAt (q y) (chartAt ℂ y y) < 0 → y ∈ range b)
    (hOrd : ∀ i, meromorphicOrderAt (q (b i)) (chartAt ℂ (b i) (b i)) = (ordCap i : WithTop ℤ))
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
  have hP : 4 ≤ P.card :=
    four_le_number_of_simple_pole_caps hGenus b ordCap hq hqm hqf hSimple hPoles hOrd
  have hSimplePole (i : I) (hi : i ∈ P) : ordCap i = -1 := (Finset.mem_filter.1 hi).2
  refine false_of_four_simple_pole_marked_caps hf e hlocal A hForward hCov hFin hFour P hP D
    (fun i _ j _ hij => hDisjoint hij) V ord ord' (fun i _ => hV i) (fun i _ => hMark i) ?_ ?_
  · intro i hi
    have h := hTurn i
    rw [hSimplePole i hi] at h
    linarith
  · intro i hi
    exact hUpperTurn i (hSimplePole i hi)

end Thurston