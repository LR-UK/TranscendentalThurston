module

public import Thurston.Levy.PlacedCapDivisorBounds
public import Thurston.Teichmuller.MarkedPlaneCovers

@[expose] public section

/-! # Winding on the moving sphere in the original rational marking -/

open Set Function Metric Topology LiZhongQC
open scoped Classical ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- Transport the divisor of the moving differential and its disk
winding identities through the marking. The upper and lower moving
surfaces can then be compared in the original sphere. -/
theorem exists_divisor_and_transported_order_bounds_for_placed_caps
    {S I : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [Fintype I]
    {A : Finset S} {K : Set S} {g : ℕ} (hg : HasGenus S g)
    (m : MarkedStructure S) [T2Space m.carrier] [ConnectedSpace m.carrier]
    [SecondCountableTopology m.carrier]
    (hIndex : HasBorderedQuadraticIndex m.carrier)
    {K' : Set m.carrier} (hK : K' = m.marking '' K)
    (C : CollaredBorderedCore (I := I) (m.markImage A) K')
    (P : ∀ i, HolomorphicCapBoundary (K := K') (C.boundary i))
    (γ : I → C(Circle, puncturedOpens A))
    (hγ : ∀ i z, C.boundary i z = m.puncturedMarking A (γ i z))
    [MeasurableSpace (puncturedOpens (m.markImage A))] [BorelSpace (puncturedOpens (m.markImage A))]
    (a : puncturedOpens (m.markImage A)) {q : puncturedOpens (m.markImage A) → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hn : q ≠ 0)
    (w : I → C(Circle, {z : ℂ // z ≠ 0})) (hEval : ∀ i z, (w i z : ℂ) = (P i).tangentValue q z)
    (o : I → ℤ) (hOrders : ∀ i, -1 ≤ o i) (hW : ∀ i, nonzeroLoopDegree (w i) = o i + 2) :
    ∃ D : Divisor S,
      (∀ x, D x < 0 → x ∈ A) ∧
      (∀ i, o i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ)) ∧
      ∀ (i : I) (d : ℂ → S), ContinuousOn d (closedBall 0 1) →
        InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K →
        d '' sphere 0 1 = range (fun z => (γ i z : S)) →
        o i + 2 = 2 + ∑ x ∈ D.support.filter (fun y => y ∈ d '' ball 0 1), D x := by
  have hGenus : HasGenus m.carrier g := hasGenus_of_homeomorph hg (X := m.closedRS) m.marking
  obtain ⟨D, hPole, hOrder, hTurn⟩ :=
    exists_divisor_and_order_bounds_for_placed_caps hIndex hGenus C P a hq hfin hn w hEval o hOrders hW
  let E := m.marking.symm.toEquiv
  let D' : Divisor S := Finsupp.domCongr E D
  have hD (x : S) : D' x = D (m.marking x) := by
    change Finsupp.equivMapDomain E D x = _
    exact Finsupp.equivMapDomain_apply E D x
  refine ⟨D', ?_, by simpa only [m.card_markImage] using hOrder, ?_⟩
  · intro x hx
    rw [hD] at hx
    exact (m.mem_markImage A x).1 (hPole _ hx)
  · intro i d hd hi ho he hb
    let d' : ℂ → m.carrier := m.marking ∘ d
    have hBall : d' '' ball 0 1 = m.marking '' (d '' ball 0 1) := image_comp _ _ _
    have hCircle : d' '' sphere 0 1 = range (fun z => (C.boundary i z : m.carrier)) := by
      rw [show d' '' sphere 0 1 = m.marking '' (d '' sphere 0 1) from image_comp _ _ _, hb, ← range_comp]
      exact congrArg range (funext fun z => (congrArg Subtype.val (hγ i z)).symm)
    have hDis : Disjoint (d' '' ball 0 1) K' := by
      rw [hBall, hK]
      exact he.image m.marking.injective.injOn subset_union_left subset_union_right
    have hSum := hTurn i d' (m.marking.continuous.comp_continuousOn hd)
      (m.marking.injective.comp_injOn hi) (hBall.symm ▸ m.marking.isOpenMap _ ho) hDis hCircle
    rw [hSum]
    congr 1
    have hSupport :
        (D.support.filter (fun y => y ∈ d' '' ball 0 1)).map E.toEmbedding =
          D'.support.filter (fun x => x ∈ d '' ball 0 1) := by
      ext x
      rw [Finset.mem_filter, Finsupp.mem_support_iff, hD, Finset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hyD, hyB⟩ := Finset.mem_filter.1 hy
        change D (m.marking (m.marking.symm y)) ≠ 0 ∧ _
        rw [m.marking.apply_symm_apply]
        refine ⟨Finsupp.mem_support_iff.1 hyD, ?_⟩
        obtain ⟨z, hz, hy⟩ := hyB
        exact ⟨z, hz, m.marking.injective (hy.trans (m.marking.apply_symm_apply y).symm)⟩
      · rintro ⟨hxD, z, hz, rfl⟩
        exact ⟨m.marking (d z), Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hxD, z, hz, rfl⟩,
          m.marking.symm_apply_apply (d z)⟩
    rw [← hSupport, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => by
      rw [hD]
      exact (congrArg D (m.marking.apply_symm_apply x)).symm

end Thurston
