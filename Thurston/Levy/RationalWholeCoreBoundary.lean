module

public import Thurston.Levy.RationalPlacedCapLift
public import Thurston.Levy.PowerCircleInjectivity

@[expose] public section

/-! # The boundary of the whole inverse of a placed core -/

open Set Function Topology

noncomputable section
namespace Thurston

/-- A placed open core that generates monodromy contains every sheet,
so its closed boundary agrees with the full inverse of the lower
boundary. The closed cores are the closures of their interiors. -/
theorem frontier_eq_preimage_of_whole_core
    {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [PathConnectedSpace E]
    [TopologicalSpace X] {K : Set X} {K' : Set E} [PathConnectedSpace (interior K : Set X)]
    {p : P → (interior K : Set X)} {q : E → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (g : C(P, E)) (hg : q ∘ g = Subtype.val ∘ p)
    (hK : closure (interior K) = K) (hK' : closure (interior K') = K')
    (hInterior : range g = interior K') {b : (interior K : Set X)}
    (e : p ⁻¹' {b}) (hπ : Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal _) b)) :
    frontier K' = q ⁻¹' frontier K := by
  have hAll := range_eq_preimage_range_of_surjective_fundamentalGroup hp hq hg e hπ
  have hInt : interior K' = q ⁻¹' interior K := by
    rw [← hInterior, hAll]
    congr 1
    exact Subtype.range_coe
  have hClosed : K' = q ⁻¹' K := by
    calc
      K' = closure (interior K') := hK'.symm
      _ = closure (q ⁻¹' interior K) := congrArg closure hInt
      _ = q ⁻¹' closure (interior K) :=
        (hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous (interior K)).symm
      _ = q ⁻¹' K := congrArg _ hK
  rw [hClosed, hq.isOpenMap.preimage_frontier_eq_frontier_preimage hq.continuous]

/-- Once the upper frontier equals the full inverse frontier, the
placed upper circles over any one lower cap exhaust that preimage. -/
theorem cap_preimage_subset_placed_upper_boundaries
    {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {q : E → X} {J : I → Type*} (β : I → C(Circle, X))
    (upper : (i : I) → J i → ClosedCircleLift q (β i))
    {K : Set X} {K' : Set E} (hFront : frontier K' = q ⁻¹' frontier K)
    (hLower : ∀ i, range (β i) ⊆ frontier K)
    (hSep : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hUpper : frontier K' ⊆ ⋃ i, ⋃ j, range (upper i j).loop) (i : I) :
    q ⁻¹' range (β i) ⊆ ⋃ j, range (upper i j).loop := by
  intro x hx
  have hxK : x ∈ frontier K' := hFront.symm ▸ hLower i hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hUpper hxK)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hk
  obtain ⟨t, rfl⟩ := hj
  have ht : q ((upper k j).loop t) ∈ range (β k) :=
    ⟨_, ((upper k j).projection t).symm⟩
  have he : k = i := by
    by_contra hn
    exact disjoint_left.1 (hSep hn) ht hx
  subst k
  exact mem_iUnion.2 ⟨j, mem_range_self t⟩

/-- The actual inverse boundary occupies one of the exhaustively
placed upper boundary components, and that component has degree one.
Its parameter circle may differ from the analytic parameter used
for the placed caps. -/
theorem exists_degree_one_boundary_of_full_preimage
    {E X I : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace X] [T2Space X]
    {q : E → X} (hq : IsCoveringMap q) {β β' : C(Circle, X)}
    (hβ : Injective β) (hβ' : Injective β') (hSame : range β' = range β)
    (L : ClosedCircleLift q β') (hL : L.degree = 1)
    (upper : I → ClosedCircleLift q β)
    (hAll : q ⁻¹' range β ⊆ ⋃ i, range (upper i).loop) :
    ∃ i, (upper i).degree = 1 ∧ range (upper i).loop = range L.loop := by
  have hProj (z : Circle) : q (L.loop z) = β' z := by
    simpa [hL, circlePower] using L.projection z
  have hBase : L.loop 1 ∈ q ⁻¹' range β := by
    rw [← hSame]
    exact ⟨1, (hProj 1).symm⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hAll hBase)
  let H := upper i
  have hLR := range_eq_connectedComponentIn_of_simple_power hq L.degree_pos hβ' L.projection
  rw [hSame] at hLR
  have hHR := range_eq_connectedComponentIn_of_simple_power hq H.degree_pos hβ H.projection
  have hEq : range H.loop = range L.loop :=
    hHR.trans ((connectedComponentIn_eq (hHR ▸ hi)).trans hLR.symm)
  have hinj : InjOn q (range L.loop) := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ he
    rw [hProj, hProj] at he
    exact congrArg L.loop (hβ' he)
  have hPow : Injective (circlePower (H.degree : ℤ)) := by
    intro z w he
    apply H.simple
    apply hinj (hEq ▸ mem_range_self z) (hEq ▸ mem_range_self w)
    rw [H.projection, H.projection, he]
  exact ⟨i, eq_one_of_injective_circlePower H.degree_pos hPow, hEq⟩

end Thurston
