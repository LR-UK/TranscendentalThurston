module

public import Thurston.Levy.PlacedClosedFilling
public import Thurston.Levy.PlacedCapBoundaryOrientation
public import Thurston.Levy.MarkedTerminalCoreCover
public import Thurston.Levy.EssentialBoundedPlacedCap

@[expose] public section

/-! # An essential terminal cap on an actual marked target -/

open Set Filter Function Metric Topology LiZhongQC TauCeti SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

/-- Choose a genuine essential cap of bounded order on the placed
terminal surface. The ambient differential and its winding are taken
on the actual marked surface, while the pole count belongs to the
filled limiting surface. -/
theorem exists_essential_terminal_cap_of_placed_core
    {S B Y : Type u}
    [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [PathConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace Y]
    {f : LocalMap S} {A : Finset S} {g : ℕ} (hg : HasGenus S g) (m : MarkedStructure S)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hIndex : HasBorderedQuadraticIndex m.carrier) (D : PuncturedEndAtlas B)
    (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i) (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1)
    {s : ℝ} (hs₀ : 0 < s) (hsr : ∀ i, s ≤ r i) :
    let A' := m.markImage A
    let K := (⋃ i, D.cap i '' {z | ‖(z : ℂ)‖ < r i})ᶜ
    let L := (⋃ i, D.cap i '' {z | ‖(z : ℂ)‖ < t i})ᶜ
    let f' (i : D.Index) : ℂ → B := (puncturedEndChart D.cap D.embedding i).symm
    letI : Finite D.Index := D.index_finite
    letI := Fintype.ofFinite D.Index
    letI : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
    ∀ (J : C(L, m.carrier)) (hJ : Injective J) (hP : ∀ x : L, J x ∉ A')
      (U : D.Index → Set ℂ) (hU : ∀ i, IsOpen (U i))
      (hUdisc : ∀ i, U i ⊆ unitDiscPuncturedOpen)
      (hF : ∀ i, MapsTo (f' i) (U i) (interior L))
      (hCircle : ∀ i (z : Circle), (r i : ℂ) * (z : ℂ) ∈ U i)
      (b : D.Index → ℂ → puncturedOpens A')
      (hb : ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z)
      (hEq : ∀ i z (hz : z ∈ U i), (b i z : m.carrier) = J ⟨f' i z, interior_subset (hF i hz)⟩)
      (γ : D.Index → C(Circle, puncturedOpens A'))
      (hγ : ∀ i z, γ i z = b i ((r i : ℂ) * (z : ℂ)))
      [MeasurableSpace (puncturedOpens A')] [BorelSpace (puncturedOpens A')]
      (a : puncturedOpens A') {q : puncturedOpens A' → ℂ → ℂ}
      (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hne : q ≠ 0)
      (w : D.Index → C(Circle, {z : ℂ // z ≠ 0}))
      (o : D.Index → ℤ) (hOrd : ∀ i, -1 ≤ o i)
      (hTurn : ∀ i, nonzeroLoopDegree (w i) = o i + 2)
      (hEval : ∀ i (z : Circle), (w i z : ℂ) = pbQD q (b i) ((r i : ℂ) * (z : ℂ)) ((r i : ℂ) * (z : ℂ)) *
        (Complex.I * ((r i : ℂ) * (z : ℂ))) ^ 2)
      (hFour : HasGenus (PunctureFilling D.cap) 0 → 4 ≤ (Finset.univ.filter fun i => o i = -1).card)
      {π : ℂ → puncturedOpens A'} (hπ : IsCoveringMap π) (hπS : Surjective π)
      (hRemove : ∀ a ∈ A', ∃ p : ℂ → ((((A' : Set m.carrier) \ {a})ᶜ) : Set m.carrier),
        IsCoveringMap p ∧ Surjective p)
      (p : Y → B) (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
      (V : Set Y) (hV : IsPathConnected V) (hSub : p ⁻¹' interior K ⊆ V)
      (I : C(V, f.regularIterateDomain (A : Set S) 1))
      (hI : ∀ z : (p ⁻¹' interior K),
        (m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 (I ⟨z, hSub z.2⟩)) : m.carrier) =
          J ⟨p z, interior_subset (punctured_core_subset_interior_of_smaller_radii D.cap D.embedding D.disjoint
            ht hr htr (interior_subset z.2))⟩)
      (y₀ : (p ⁻¹' interior K)),
      ∃ i, IsEssentialLoop (γ i) ∧ ¬ IsPeripheralLoop A' (γ i) ∧
        o i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ) := by
  intro A' K L f' J hJ hP U hU hUdisc hF hCircle b hb hEq γ hγ _ _ a q hq hfin hne w o hOrd hTurn hEval
    hFour π hπ hπS hRemove p hp hFin V hV hSub I hI y₀
  let : T2Space m.carrier := m.marking.t2Space
  let : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  let : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  let : Finite D.Index := D.index_finite
  let : Fintype D.Index := Fintype.ofFinite _
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let : CompactSpace (PunctureFilling D.cap) := D.compact_filling
  let C := J '' ((Subtype.val : L → B) ⁻¹' K)
  have hKL : K ⊆ interior L :=
    punctured_core_subset_interior_of_smaller_radii D.cap D.embedding D.disjoint ht hr htr
  obtain ⟨core, T, F, H, hC, hSide, hMatch, hBoundary⟩ :=
    exists_filling_and_collaredCore_of_stable_placement D.cap D.embedding D.disjoint t r ht hr htr hs₀ hsr A' J hJ hP
  have hGamma (i : D.Index) : core.boundary i = γ i := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    rw [hBoundary i z, hγ i z, hEq i _ (hCircle i z)]
    apply congrArg J
    apply Subtype.ext
    exact (puncturedEndChart_symm D.cap D.embedding i (puncturedCapCircle ((ht i).trans (htr i)) (hr i) z)).symm
  choose P hR hChart using fun i => exists_holomorphicCapBoundary_of_placed_round_chart D t r ht htr hr i J hJ
    (hU i) (hUdisc i) (hF i) (hCircle i) (b i) (hb i) (hEq i) (core.boundary i)
      (fun z => by rw [hGamma i, hγ])
  have hEval' (i : D.Index) (z : Circle) : (w i z : ℂ) = (P i).tangentValue q z := by
    rw [HolomorphicCapBoundary.tangentValue, hR i, hChart i]
    exact hEval i z
  obtain ⟨x, hPath, hCov, hInf, p', J', hCov', hFin', hComm⟩ :=
    exists_marked_terminal_core_cover m hf hs hA hiso hIslands hKL J hJ hP hp hFin hV hSub I hI
  let q' := fun z : connectedComponent x => m.puncturedMarking A (f.regularIterateMap (A : Set S) 1 z)
  let y := p' y₀
  let e : p' ⁻¹' {y} := ⟨y₀, rfl⟩
  let : PathConnectedSpace (connectedComponent x) := hPath
  have hfiber : Finite (p' ⁻¹' {y}) := Set.finite_coe_iff.2 (hFin' y)
  have hInfiber : Infinite (q' ⁻¹' {Subtype.val y}) := Set.infinite_coe_iff.2 (hInf (Subtype.val y))
  obtain ⟨i, hEss, hPer, hBound⟩ := @exists_essential_bounded_boundary_of_placed_cap
    D.Index m.carrier (PunctureFilling D.cap) (p ⁻¹' interior K) (connectedComponent x)
    _ _ _ _ _ _ _ _ _ _ _ hPath A' C (A' : Set m.carrier) T hIndex g
    (hasGenus_of_homeomorph hg (X := m.closedRS) m.marking) core hC hSide F H hMatch P _ _
    a q hq hfin hne w hEval' o hOrd hTurn hFour subset_rfl π hπ hπS hRemove
    p' q' hCov' hCov J' hComm y e hfiber hInfiber
  exact ⟨i, hGamma i ▸ hEss, hGamma i ▸ hPer, by simpa only [A', m.card_markImage] using hBound⟩

end Thurston
