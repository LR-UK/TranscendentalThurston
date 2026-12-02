module

public import Thurston.Levy.ExcludeSmallMarkedDisc
public import Thurston.Levy.RationalCentredCapCharts
public import Thurston.Levy.RationalPlacedCapCriterion
public import Thurston.Levy.RationalPlacedSphere
public import Thurston.Levy.RationalRegularCoreBoundary

@[expose] public section

/-! # Essentiality of the rational terminal cap from the placed cores -/

open Set Function Metric Topology LiZhongQC TauCeti
open scoped Classical
noncomputable section
namespace Thurston

/-- In a marked sphere, the placed intermediate core and its deeper
cover force an essential boundary. The lower winding is taken on the
outward discs, and the upper winding is used on an actual inverse disc. -/
theorem exists_essential_boundary_of_rational_placed_cores
    {S I X Y : Type*} [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]
    [ChartedSpace ℂ S] [Fintype I] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y]
    {A : Finset S} {K K' : Set S} {T : Set X} {f : S → S} {m : ℕ}
    (hg : HasGenus S 0) (core : CollaredBorderedCore (I := I) A K) (hK : IsCompact K)
    (hSide : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    (F : ClosedDiscFilling I X T) (H : T ≃ₜ K)
    (hMatch : ∀ i (x : T), (x : X) ∈ F.boundary i ↔
      (H x : S) ∈ range (fun z => (core.boundary i z : S)))
    (D : Divisor S) (ordCap : I → ℤ) (hPole : ∀ x, D x < 0 → x ∈ A)
    (hFourCaps : HasGenus X 0 → 4 ≤ (Finset.univ.filter fun i => ordCap i = -1).card)
    (hTurn : ∀ (i : I) (d : ℂ → S), ContinuousOn d (closedBall 0 1) →
      InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
      d '' sphere 0 1 = range (fun t => (core.boundary i t : S)) →
      ordCap i + 2 = 2 + ∑ x ∈ D.support.filter (fun x => x ∈ d '' ball 0 1), D x)
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hRemove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set S) \ {a})ᶜ) : Set S),
      IsCoveringMap p ∧ Surjective p)
    (hf : Continuous f) (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f x (e x))
    (hForward : MapsTo f (A : Set S) (A : Set S))
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (hFourMarks : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    [PathConnectedSpace ((f^[m]) ⁻¹' ((A : Set S)ᶜ))]
    (hMap : MapsTo (f^[m]) K' K)
    (hClosed : IsClosed K') (hDense : K' ⊆ closure (interior K'))
    {p : Y → ↥((Subtype.val : puncturedOpens A → S) ⁻¹' interior K)}
    (hp : IsCoveringMap p) (g : C(Y, ↥((f^[m]) ⁻¹' ((A : Set S)ᶜ))))
    (hComm : ((A : Set S)ᶜ).restrictPreimage (f^[m]) ∘ g = Subtype.val ∘ p)
    (hRange : range g = Subtype.val ⁻¹' interior K')
    (y : ↥((Subtype.val : puncturedOpens A → S) ⁻¹' interior K)) (u : p ⁻¹' {y})
    {J : I → Type*}
    (upper : (i : I) → J i →
      ClosedCircleLift (((A : Set S)ᶜ).restrictPreimage (f^[m])) (core.boundary i))
    (hBoundary : ∀ i j, range (fun t => ((upper i j).loop t : S)) ⊆ K')
    (hExhaust : ∀ x : ↥((f^[m]) ⁻¹' ((A : Set S)ᶜ)), (x : S) ∈ frontier K' →
      x ∈ ⋃ i, ⋃ j, range (upper i j).loop)
    (ordUpper : (i : I) → J i → ℤ)
    (hOrders : ∀ i j, ordUpper i j + 2 = ((upper i j).degree : ℤ) * (ordCap i + 2))
    (D' : S → ℤ)
    (hUpperTurn : ∀ (i : I) (j : J i) (x : S) (d : ℂ → S),
      ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) →
      Disjoint (d '' ball 0 1) K' → d '' ball 0 1 = connectedComponentIn K'ᶜ x →
      d '' sphere 0 1 = range (fun t => ((upper i j).loop t : S)) →
      frontier (connectedComponentIn K'ᶜ x) = range (fun t => ((upper i j).loop t : S)) →
      ∃ V' : Finset S, (V' : Set S) ⊆ connectedComponentIn K'ᶜ x ∧
        (∀ y ∈ V', D' y < 0 → y ∈ A) ∧ ordUpper i j + 2 = 2 + ∑ y ∈ V', D' y) :
    ∃ i, IsEssentialLoop (core.boundary i) ∧ ¬ IsPeripheralLoop A (core.boundary i) := by
  let C (i : I) := range (fun z => (core.boundary i z : S))
  have hJ (i : I) : IsJordanCurve (C i) := isJordanCurve_range
    (continuous_subtype_val.comp (core.boundary i).continuous) (Subtype.val_injective.comp (core.simple i))
  have hNo := not_subset_small_marked_disc_of_cap_turning F H C hMatch hK
    (core.pathConnected.nonempty.mono interior_subset) core.pathConnected.isConnected.isPreconnected
    core.closure_interior hJ core.frontier_eq core.disjoint_boundary hSide A D ordCap hPole hFourCaps hTurn
  by_contra! hBad
  have hBad' (i : I) : ¬ IsEssentialLoop (core.boundary i) ∨ IsPeripheralLoop A (core.boundary i) :=
    or_iff_not_imp_left.2 (by simpa using hBad i)
  have hCoreBoundary (i : I) : C i ⊆ frontier K := by
    rw [core.frontier_eq]
    exact subset_iUnion C i
  obtain ⟨d, marks, hd, hout, hDisj⟩ := exists_pairwise_disjoint_outward_cap_discs K
    core.pathConnected.isConnected.isPreconnected core.closure_interior hNo A.finite_toSet hπ hπS hRemove
    core.boundary core.simple hCoreBoundary core.closed core.disjoint_boundary hBad'
  choose hCont hInj hLoc hOpen hCircle hCard hMarks using hd
  have hFront (i : I) : frontier (d i '' ball (0 : ℂ) 1) = C i :=
    (closure_frontier_embedded_disc (hCont i) (hInj i) (hOpen i)).2.trans (hCircle i)
  have hFrontSub (i : I) : frontier (d i '' ball (0 : ℂ) 1) ⊆ K := by
    rw [hFront i]
    exact (hCoreBoundary i).trans (frontier_subset_closure.trans core.closed.closure_eq.subset)
  have hDisc : Pairwise fun i j => Disjoint (d i '' closedBall (0 : ℂ) 1) (d j '' closedBall (0 : ℂ) 1) := by
    intro i j hij
    rw [← (closure_frontier_embedded_disc (hCont i) (hInj i) (hOpen i)).1,
      ← (closure_frontier_embedded_disc (hCont j) (hInj j) (hOpen j)).1]
    apply pairwise_disjoint_closed_outward_caps hout hFrontSub hDisj _ hij
    intro k l hkl
    rw [hFront k, hFront l]
    exact core.disjoint_boundary hkl
  have hGenus := hasGenus_zero_of_outward_discs_in_sphere hg core F H hMatch d hLoc hInj hout hDisc hCircle
  have hSmall (i : I) : ((d i '' closedBall (0 : ℂ) 1) ∩ (A : Set S)).Subsingleton :=
    fun x hx y hy => Finset.card_le_one.1 (hCard i) x (hMarks i hx) y (hMarks i hy)
  have hAvoid (i : I) : Disjoint (d i '' sphere (0 : ℂ) 1) (A : Set S) := by
    rw [hCircle i]
    exact Set.disjoint_left.2 (by rintro _ ⟨t, rfl⟩; exact (core.boundary i t).2)
  obtain ⟨caps, hCaps⟩ := exists_centred_marked_cap_charts_of_outward_discs A d hLoc hInj hSmall hAvoid hDisc
  have hAll (i : I) := rational_regular_cap_preimages_of_inessential_core_boundary core hNo hπ hπS hRemove
    hBad' (f^[m]) (hf.iterate m) hCov hClosed hDense hp g hComm hRange y u upper hExhaust i
  let V (i : I) := D.support.filter (fun x => x ∈ d i '' ball (0 : ℂ) 1)
  exact false_of_four_poles_and_placed_cap_winding hf e hLocal A hForward hCov hFin hFourMarks ordCap
    (hFourCaps hGenus) caps K K' hMap (fun i => by rw [(hCaps i).1]; exact hout i)
    (fun i j hij => by
      change Disjoint (caps i).disc (caps j).disc
      rw [(hCaps i).1, (hCaps j).1]
      exact hDisj hij)
    core.boundary core.simple (fun i => (hCircle i).symm.trans (hCaps i).2.symm) upper hAll hBoundary
    V D D' (fun i x hx => (hCaps i).1.symm ▸ (Finset.mem_filter.1 hx).2)
    (fun _ x _ => hPole x)
    (fun i => hTurn i (d i) (hCont i).continuousOn (hInj i) (hOpen i) (hout i) (hCircle i))
    ordUpper hOrders hUpperTurn

end Thurston
