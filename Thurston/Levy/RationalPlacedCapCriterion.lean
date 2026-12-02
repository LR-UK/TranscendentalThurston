module

public import Thurston.Levy.RationalFiniteAreaCaps
public import Thurston.Levy.RationalPlacedInverseRegion

@[expose] public section

/-! # The rational cap contradiction from placed lower and upper levels -/

open Set Function Metric Topology MeasureTheory LiZhongQC TauCeti
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- Four simple poles on the limiting component contradict the winding
of the placed complementary discs and their degree-one inverse discs. -/
theorem false_of_four_poles_and_placed_cap_winding
    {S I : Type*} [TopologicalSpace S] [T2Space S] [Fintype I]
    {f : S → S} (hf : Continuous f) (e : S → ℕ)
    (hlocal : ∀ x, IsLocalPowerAt f x (e x))
    (A : Finset S) (hForward : MapsTo f (A : Set S) (A : Set S)) {m : ℕ}
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (ordCap : I → ℤ) (hFourCaps : 4 ≤ (Finset.univ.filter fun i => ordCap i = -1).card)
    (D : I → CentredMarkedCap A) (K K' : Set S) (hMap : MapsTo (f^[m]) K' K)
    (hOut : ∀ i, Disjoint (D i).disc K)
    (hDisjoint : Pairwise fun i j => Disjoint (D i).disc (D j).disc)
    (β : I → C(Circle, ↥((A : Set S)ᶜ))) (hβ : ∀ i, Injective (β i))
    (hβRange : ∀ i, range (fun t => (β i t : S)) = (D i).chart.symm '' sphere (0 : ℂ) 1)
    {J : I → Type*}
    (upper : (i : I) → J i → ClosedCircleLift (((A : Set S)ᶜ).restrictPreimage (f^[m])) (β i))
    (hAll : ∀ i, (((A : Set S)ᶜ).restrictPreimage (f^[m])) ⁻¹' range (β i) ⊆
      ⋃ j, range (upper i j).loop)
    (hBoundary : ∀ i j, range (fun t => ((upper i j).loop t : S)) ⊆ K')
    (V : I → Finset S) (ord ord' : S → ℤ)
    (hV : ∀ i, (V i : Set S) ⊆ (D i).disc)
    (hMark : ∀ i, ∀ x ∈ V i, ord x < 0 → x ∈ A)
    (hTurn : ∀ i, ordCap i + 2 = 2 + ∑ x ∈ V i, ord x)
    (ordUpper : (i : I) → J i → ℤ)
    (hOrders : ∀ i j, ordUpper i j + 2 = ((upper i j).degree : ℤ) * (ordCap i + 2))
    (hUpperTurn : ∀ (i : I) (j : J i) (x : S) (d : ℂ → S),
      ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) →
      Disjoint (d '' ball 0 1) K' → d '' ball 0 1 = connectedComponentIn K'ᶜ x →
      d '' sphere 0 1 = range (fun t => ((upper i j).loop t : S)) →
      frontier (connectedComponentIn K'ᶜ x) = range (fun t => ((upper i j).loop t : S)) →
      ∃ V' : Finset S, (V' : Set S) ⊆ connectedComponentIn K'ᶜ x ∧
        (∀ y ∈ V', ord' y < 0 → y ∈ A) ∧ ordUpper i j + 2 = 2 + ∑ y ∈ V', ord' y) :
    False := by
  classical
  let P := Finset.univ.filter fun i => ordCap i = -1
  have hP : 4 ≤ P.card := hFourCaps
  refine false_of_four_simple_pole_discs_and_every_unramified_pullback f e A hForward
    hFour P hP (fun i => (D i).disc) V ord ord' (fun i _ => hV i) ?_
    (fun i _ j _ hij => hDisjoint hij) (fun i _ => hMark i) ?_ ?_
  · intro i _ x hx y hy hxA hyA
    exact ((D i).centre_eq_of_mem_disc_and_marks hx hxA).trans
      ((D i).centre_eq_of_mem_disc_and_marks hy hyA).symm
  · intro i hi
    have hSimple : ordCap i = -1 := (Finset.mem_filter.1 hi).2
    have h := hTurn i
    rw [hSimple] at h
    exact h
  · intro i hi a ha haA x hxa hu
    let C := D i
    have hSimple : ordCap i = -1 := (Finset.mem_filter.1 hi).2
    have hR : 0 < C.radius := zero_lt_one.trans C.one_lt_radius
    have hCenter := C.centre_eq_of_mem_disc_and_marks ha haA
    obtain ⟨g, hg, -, hg₀⟩ := exists_marked_cap_inverse_of_unramifiedAlong hf e hlocal _ hCov
      hFin C.chart hR C.ball_subset_target C.marked_subset_centre (hxa.trans hCenter) hu
    have hu' : UnramifiedAlong f e m (g ⟨0, mem_ball_self hR⟩) := hg₀.symm ▸ hu
    obtain ⟨j, hDegree, hFront, hRegion⟩ := exists_placed_degree_one_inverse_region C hlocal
      hCov g hg hu' K K' (hOut i) hMap (hβ i) (hβRange i) (upper i) (hAll i) (hBoundary i)
    rw [hg₀] at hRegion
    have hInj : Injective g := by
      intro z w he
      apply Subtype.ext
      apply C.chart.symm.injOn (C.ball_subset_target z.2) (C.ball_subset_target w.2)
      rw [← hg z, ← hg w, he]
    obtain ⟨hOpen, hFr⟩ := inverseDisc_open_and_frontier_of_unramifiedAlong C hlocal hCov g hg hu'
    let d (z : ℂ) : S := if hz : z ∈ ball 0 C.radius then g ⟨z, hz⟩ else x
    have hd (z : ℂ) (hz : z ∈ ball 0 C.radius) : d z = g ⟨z, hz⟩ := dite_eq_left hz
    have hBall : closedBall (0 : ℂ) 1 ⊆ ball 0 C.radius := closedBall_subset_ball C.one_lt_radius
    have hDisc : d '' ball 0 1 = C.inverseDisc g := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hBall (ball_subset_closedBall hw)⟩, hw, (hd w _).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hd w w.2⟩
    have hdCont : ContinuousOn d (ball 0 C.radius) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.continuous.congr fun z => (hd z z.2).symm
    have hdInj : InjOn d (closedBall 0 1) := by
      intro z hz w hw he
      rw [hd z (hBall hz), hd w (hBall hw)] at he
      exact congrArg Subtype.val (hInj he)
    have hdOut : Disjoint (d '' ball 0 1) K' := by
      rw [hDisc, ← hRegion]
      exact Set.disjoint_left.2 (fun _ hy hk => connectedComponentIn_subset _ _ hy hk)
    have hdFront : d '' sphere 0 1 = range (fun t => ((upper i j).loop t : S)) := by
      rw [← hFront, hFr]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, sphere_subset_ball C.one_lt_radius hw⟩, hw, (hd w _).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hd w w.2⟩
    obtain ⟨V', hV', hMark', hTurn'⟩ := hUpperTurn i j x d (hdCont.mono hBall) hdInj
      (hDisc.symm ▸ hOpen) hdOut (hDisc.trans hRegion.symm) hdFront (by rw [hRegion, hFront])
    have hUpperOne : ordUpper i j + 2 = 1 := by
      rw [hOrders, hDegree, hSimple]
      decide
    refine ⟨C.inverseDisc g, V', ⟨⟨0, mem_ball_self hR⟩, mem_ball_self one_pos, hg₀⟩,
      hRegion ▸ hV', ?_, ?_, hMark', hUpperOne.symm.trans hTurn'⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hg z).symm⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      apply congrArg g
      apply Subtype.ext
      apply C.chart.symm.injOn (C.ball_subset_target z.2) (C.ball_subset_target w.2)
      rwa [← hg z, ← hg w]

/-- The all-inessential case leads to a contradiction once the
placements provide the compactified intermediate sphere and the
boundary winding identities. The upper winding identity is used
only on the actual degree-one inverse component constructed in
this theorem. -/
theorem false_of_rational_placed_cap_winding
    {S I X : Type*} [TopologicalSpace S] [T2Space S] [Fintype I]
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
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hArea : quadDiffNorm q ≠ ⊤) (hNonzero : q ≠ 0)
    (ordCap : I → ℤ)
    (hOrd : ∀ i, meromorphicOrderAt (extendPuncturedQD x₀ q (b i)) (chartAt ℂ (b i) (b i)) =
      (ordCap i : WithTop ℤ))
    (D : I → CentredMarkedCap A) (K K' : Set S) (hMap : MapsTo (f^[m]) K' K)
    (hOut : ∀ i, Disjoint (D i).disc K)
    (hDisjoint : Pairwise fun i j => Disjoint (D i).disc (D j).disc)
    (β : I → C(Circle, ↥((A : Set S)ᶜ))) (hβ : ∀ i, Injective (β i))
    (hβRange : ∀ i, range (fun t => (β i t : S)) = (D i).chart.symm '' sphere (0 : ℂ) 1)
    {J : I → Type*}
    (upper : (i : I) → J i → ClosedCircleLift (((A : Set S)ᶜ).restrictPreimage (f^[m])) (β i))
    (hAll : ∀ i, (((A : Set S)ᶜ).restrictPreimage (f^[m])) ⁻¹' range (β i) ⊆
      ⋃ j, range (upper i j).loop)
    (hBoundary : ∀ i j, range (fun t => ((upper i j).loop t : S)) ⊆ K')
    (V : I → Finset S) (ord ord' : S → ℤ)
    (hV : ∀ i, (V i : Set S) ⊆ (D i).disc)
    (hMark : ∀ i, ∀ x ∈ V i, ord x < 0 → x ∈ A)
    (hTurn : ∀ i, ordCap i + 2 = 2 + ∑ x ∈ V i, ord x)
    (ordUpper : (i : I) → J i → ℤ)
    (hOrders : ∀ i j, ordUpper i j + 2 = ((upper i j).degree : ℤ) * (ordCap i + 2))
    (hUpperTurn : ∀ (i : I) (j : J i) (x : S),
      frontier (connectedComponentIn K'ᶜ x) = range (fun t => ((upper i j).loop t : S)) →
      ∃ V' : Finset S, (V' : Set S) ⊆ connectedComponentIn K'ᶜ x ∧
        (∀ y ∈ V', ord' y < 0 → y ∈ A) ∧ ordUpper i j + 2 = 2 + ∑ y ∈ V', ord' y) :
    False := by
  exact false_of_four_poles_and_placed_cap_winding hf e hlocal A hForward hCov hFin hFour ordCap
    (four_le_number_of_finite_area_simple_pole_caps hGenus b x₀ hU hq hArea hNonzero ordCap hOrd)
    D K K' hMap hOut hDisjoint β hβ hβRange upper hAll hBoundary V ord ord' hV hMark
    hTurn ordUpper hOrders (fun i j x _ _ _ _ _ _ _ hFr => hUpperTurn i j x hFr)

end Thurston
