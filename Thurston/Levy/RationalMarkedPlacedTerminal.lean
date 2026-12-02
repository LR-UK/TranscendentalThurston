module

public import Thurston.Levy.RationalPlacedTerminalCap
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Obstruction.RationalCapDepth

@[expose] public section

/-! # Essentiality from the intermediate and deeper marked rational cores -/

open Set Function Filter Metric Topology LiZhongQC TauCeti
open scoped Classical ContDiff Manifold
noncomputable section
namespace Thurston

/-- A finite tower of placed rational cores gives an essential
boundary at the intermediate level. The upper boundary orders are
read on the actual inverse components of the original rational cover. -/
theorem exists_essential_rational_cap_of_two_placed_cores
    {S I J X Y : Type*}
    [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S]
    [Fintype I] [Fintype J] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {A : Finset S} {K L : Set S} {T : Set X} {f : S → S} {m : ℕ}
    (hg : HasGenus S 0) (core : CollaredBorderedCore (I := I) A K)
    (core' : CollaredBorderedCore (I := J) A L) (hK : IsCompact K)
    (hSide : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    (F : ClosedDiscFilling I X T) (H : T ≃ₜ K)
    (hMatch : ∀ i (x : T), (x : X) ∈ F.boundary i ↔
      (H x : S) ∈ range (fun z => (core.boundary i z : S)))
    (D D' : Divisor S) (ord : I → ℤ) (ord' : J → ℤ)
    (hPole : ∀ x, D x < 0 → x ∈ A) (hPole' : ∀ x, D' x < 0 → x ∈ A)
    (hFourCaps : HasGenus X 0 → 4 ≤ (Finset.univ.filter fun i => ord i = -1).card)
    (hTurn : ∀ (i : I) (d : ℂ → S), ContinuousOn d (closedBall 0 1) →
      InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
      d '' sphere 0 1 = range (fun t => (core.boundary i t : S)) →
      ord i + 2 = 2 + ∑ x ∈ D.support.filter (fun x => x ∈ d '' ball 0 1), D x)
    (hTurn' : ∀ (j : J) (d : ℂ → S), ContinuousOn d (closedBall 0 1) →
      InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) L →
      d '' sphere 0 1 = range (fun t => (core'.boundary j t : S)) →
      ord' j + 2 = 2 + ∑ x ∈ D'.support.filter (fun x => x ∈ d '' ball 0 1), D' x)
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hRemove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set S) \ {a})ᶜ) : Set S),
      IsCoveringMap p ∧ Surjective p)
    (hf : Continuous f) (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f x (e x))
    (hForward : MapsTo f (A : Set S) (A : Set S))
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, (f ⁻¹' {y}).Finite)
    (hFourMarks : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (hMap : MapsTo (f^[m]) L K)
    {p : Y → ↥((Subtype.val : puncturedOpens A → S) ⁻¹' interior K)}
    (hp : IsCoveringMap p) (q : C(Y, ↥((f^[m]) ⁻¹' ((A : Set S)ᶜ))))
    (hComm : ((A : Set S)ᶜ).restrictPreimage (f^[m]) ∘ q = Subtype.val ∘ p)
    (hRange : range q = Subtype.val ⁻¹' interior L) (u : Y)
    (parent : J → I) (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (hPower : ∀ j z, f^[m] (core'.boundary j z : S) =
      (core.boundary (parent j) (circlePower (deg j : ℤ) z) : S))
    (hOrder : ∀ j, ord' j + 2 = (deg j : ℤ) * (ord (parent j) + 2)) :
    ∃ i, IsEssentialLoop (core.boundary i) ∧ ¬ IsPeripheralLoop A (core.boundary i) := by
  let G := (f^[m]) ⁻¹' ((A : Set S)ᶜ)
  let : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_regular_source_of_finite_iterate f hFin A m ⟨q u, (q u).2⟩)
  let J' (i : I) := {j : J // parent j = i}
  have hRegular (j : J) (z : Circle) : (core'.boundary j z : S) ∈ G := by
    change f^[m] (core'.boundary j z : S) ∈ ((A : Set S)ᶜ)
    rw [hPower]
    exact (core.boundary _ _).2
  let β (j : J) : C(Circle, G) :=
    ⟨fun z => ⟨core'.boundary j z, hRegular j z⟩,
      (continuous_subtype_val.comp (core'.boundary j).continuous).subtype_mk (hRegular j)⟩
  let cover := ((A : Set S)ᶜ).restrictPreimage (f^[m])
  let Z (i : I) (j : J' i) : ClosedCircleLift cover (core.boundary i) :=
    ClosedCircleLift.of_cap_power cover (core.boundary i) (β j)
      (fun _ _ he => core'.simple j (Subtype.ext (congrArg (fun y : G => (y : S)) he))) (hdeg j)
      (fun z => Subtype.ext (by
        change f^[m] (core'.boundary j z : S) = (core.boundary i (circlePower (deg j : ℤ) z) : S)
        simpa only [j.2] using hPower j z))
  have hZ (i : I) (j : J' i) (z : Circle) : ((Z i j).loop z : S) = core'.boundary j z := rfl
  have hZrange (i : I) (j : J' i) : (range fun z => ((Z i j).loop z : S)) =
      range (fun z => (core'.boundary j z : S)) :=
    congrArg range (funext (hZ i j))
  have hZorder (i : I) (j : J' i) :
      ord' (j : J) + 2 = ((Z i j).degree : ℤ) * (ord i + 2) := by
    change _ = (deg j : ℤ) * (ord i + 2)
    rw [hOrder, j.2]
  have hZboundary (i : I) (j : J' i) : (range fun z => ((Z i j).loop z : S)) ⊆ L := by
    rw [hZrange]
    exact (subset_iUnion (fun k => range (fun z => (core'.boundary k z : S))) j).trans
      (core'.frontier_eq.symm ▸ frontier_subset_closure.trans core'.closed.closure_eq.subset)
  have hZall (x : G) (hx : (x : S) ∈ frontier L) : x ∈ ⋃ i, ⋃ j, range (Z i j).loop := by
    obtain ⟨j, z, hz⟩ : ∃ j : J, ∃ z : Circle, (core'.boundary j z : S) = x := by
      obtain ⟨j, hz⟩ := mem_iUnion.1 (core'.frontier_eq ▸ hx)
      obtain ⟨z, he⟩ := hz
      exact ⟨j, z, he⟩
    let j' : J' (parent j) := ⟨j, rfl⟩
    exact mem_iUnion.2 ⟨parent j, mem_iUnion.2 ⟨j', ⟨z, Subtype.ext ((hZ _ j' z).trans hz)⟩⟩⟩
  refine exists_essential_boundary_of_rational_placed_cores hg core hK hSide F H hMatch
    D ord hPole hFourCaps hTurn hπ hπS hRemove hf e hLocal hForward hCov
    (fun y => finite_preimage_iterate_of_finite_fibres hFin (finite_singleton y) m)
    hFourMarks hMap core'.closed core'.closure_interior hp q hComm hRange (p u) ⟨u, rfl⟩
    Z hZboundary hZall (fun _ j => ord' j) hZorder D' ?_
  intro i j x d hd hi ho he hComp hFront _
  let V := D'.support.filter (fun y => y ∈ d '' ball 0 1)
  exact ⟨V, fun _ hx => hComp ▸ (Finset.mem_filter.1 hx).2, fun y _ => hPole' y,
    hTurn' j d hd hi ho he (hFront.trans (hZrange i j))⟩

end Thurston
