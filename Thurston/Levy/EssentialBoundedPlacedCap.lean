module

public import Thurston.Levy.EssentialBoundaryFromTurning
public import Thurston.Levy.PlacedCapDivisorBounds

@[expose] public section

/-! # Essentiality and the order bound of a terminal cap -/

open Set Function Metric Topology Filter TauCeti LiZhongQC
open scoped Classical ContDiff Manifold
noncomputable section
namespace Thurston

universe u v w

/-- The actual winding data give an essential nonperipheral boundary
of bounded order, when the interior of the placed core supports the
limiting finite cover inside an infinite regular covering component. -/
theorem exists_essential_bounded_boundary_of_placed_cap
    {I X : Type u} {Y : Type v} {Z E : Type w}
    [Fintype I] [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [ConnectedSpace X]
    [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [TopologicalSpace E] [PathConnectedSpace E]
    {A : Finset X} {K L : Set X} {T : Set Y}
    (hIndex : HasBorderedQuadraticIndex X) {g : ℕ} (hg : HasGenus X g)
    (core : CollaredBorderedCore (I := I) A K) (hK : IsCompact K)
    (hSide : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    (F : ClosedDiscFilling I Y T) (H : T ≃ₜ K)
    (hMatch : ∀ i (x : T), (x : Y) ∈ F.boundary i ↔
      (H x : X) ∈ range (fun t => (core.boundary i t : X)))
    (P : ∀ i, HolomorphicCapBoundary (K := K) (core.boundary i))
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    (a : puncturedOpens A) {q : puncturedOpens A → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hn : q ≠ 0)
    (u : I → C(Circle, {z : ℂ // z ≠ 0})) (hEval : ∀ i t, (u i t : ℂ) = (P i).tangentValue q t)
    (m : I → ℤ) (hPoleOrder : ∀ i, -1 ≤ m i)
    (hW : ∀ i, nonzeroLoopDegree (u i) = m i + 2)
    (hFour : HasGenus Y 0 → 4 ≤ (Finset.univ.filter fun j => m j = -1).card)
    (hL : L ⊆ (A : Set X))
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hRemove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set X) \ {a})ᶜ) : Set X),
      IsCoveringMap p ∧ Surjective p)
    {p : Z → ↥((Subtype.val : (Lᶜ : Set X) → X) ⁻¹' interior K)}
    {r : E → (Lᶜ : Set X)} (hp : IsCoveringMap p) (hr : IsCoveringMap r)
    (f : C(Z, E)) (hf : r ∘ f = Subtype.val ∘ p)
    (y : ↥((Subtype.val : (Lᶜ : Set X) → X) ⁻¹' interior K)) (e : p ⁻¹' {y})
    [Finite (p ⁻¹' {y})] [Infinite (r ⁻¹' {(y : (Lᶜ : Set X))})] :
    ∃ i, IsEssentialLoop (core.boundary i) ∧ ¬ IsPeripheralLoop A (core.boundary i) ∧
      m i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ) := by
  obtain ⟨D, hPole, hBound, hTurn⟩ :=
    exists_divisor_and_order_bounds_for_placed_caps hIndex hg core P a hq hfin hn u hEval m hPoleOrder hW
  obtain ⟨i, hEssential, hPeripheral⟩ := exists_essential_boundary_of_cap_turning_and_cover_placement
    core hK hSide F H hMatch D m hPole hFour hTurn hL hπ hπS hRemove hp hr f hf y e
  exact ⟨i, hEssential, hPeripheral, hBound i⟩

end Thurston
