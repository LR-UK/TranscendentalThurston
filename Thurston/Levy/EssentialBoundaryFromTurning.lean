module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Levy.ExcludeSmallMarkedDisc

@[expose] public section

/-! # Essential boundary circles from cap winding and cover degree -/

open Set Function Metric Topology Filter TauCeti LiZhongQC
open scoped Classical

namespace Thurston

/-- The last target core of the cap argument has an essential
nonperipheral boundary. Its filling and the winding identity
exclude containment in a small marked disc. If all boundaries
were trivial or peripheral, the compact finite cover would have
to lie in a finite orbit of the connected infinite cover. -/
theorem exists_essential_boundary_of_cap_turning_and_cover_placement
    {I X Y Z E : Type*} [Fintype I] [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [PreconnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [TopologicalSpace E] [PathConnectedSpace E]
    {A : Finset X} {K P : Set X} {L : Set Y}
    (core : CollaredBorderedCore (I := I) A K) (hK : IsCompact K)
    (hSide : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    (F : ClosedDiscFilling I Y L) (H : L ≃ₜ K)
    (hMatch : ∀ i (x : L), (x : Y) ∈ F.boundary i ↔
      (H x : X) ∈ range (fun t => (core.boundary i t : X)))
    (D : Divisor X) (m : I → ℤ) (hPole : ∀ x, D x < 0 → x ∈ A)
    (hFour : HasGenus Y 0 → 4 ≤ (Finset.univ.filter fun j => m j = -1).card)
    (hTurn : ∀ (i : I) (d : ℂ → X), ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) →
      IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
      d '' sphere 0 1 = range (fun t => (core.boundary i t : X)) →
      m i + 2 = 2 + ∑ x ∈ D.support.filter (fun x => x ∈ d '' ball 0 1), D x)
    (hP : P ⊆ (A : Set X))
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set X) \ {a})ᶜ) : Set X),
      IsCoveringMap p ∧ Surjective p)
    {p : Z → ↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K)}
    {q : E → (Pᶜ : Set X)} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (f : C(Z, E)) (hf : q ∘ f = Subtype.val ∘ p)
    (y : ↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K)) (e : p ⁻¹' {y})
    [Finite (p ⁻¹' {y})] [Infinite (q ⁻¹' {(y : (Pᶜ : Set X))})] :
    ∃ i, IsEssentialLoop (core.boundary i) ∧ ¬ IsPeripheralLoop A (core.boundary i) := by
  let C (i : I) := range (fun t => (core.boundary i t : X))
  have hJ (i : I) : IsJordanCurve (C i) :=
    isJordanCurve_range (continuous_subtype_val.comp (core.boundary i).continuous)
      (Subtype.val_injective.comp (core.simple i))
  have hNo := not_subset_small_marked_disc_of_cap_turning F H C hMatch hK
    (core.pathConnected.nonempty.mono interior_subset) core.pathConnected.isConnected.isPreconnected
    core.closure_interior hJ core.frontier_eq core.disjoint_boundary hSide A D m hPole hFour hTurn
  exact exists_essential_boundary_of_finite_cover_placement core hP hNo hπ hπS hremove hp hq f hf y e

end Thurston
