module

public import Thurston.Levy.PlacedClosedFilling
public import Thurston.Levy.PlacedCapBoundaryOrientation
public import Thurston.Levy.RationalPlacedWindingTransport
public import Thurston.Levy.StableCoverCapSystem
public import Thurston.Levy.PlacedEndCircle

@[expose] public section

/-! # Placed stable cores and their divisor windings in the original sphere -/

open Set Function Filter Metric Topology LiZhongQC TauCeti
open scoped Classical ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- Read a stable core and its moving differential in the original
marking. The placement also specifies the exact boundary orientation
used for the divisor formula. -/
theorem exists_marked_cap_core_with_winding
    {S B : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [PathConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {A : Finset S} {g : ℕ} (hg : HasGenus S g) (m : MarkedStructure S)
    (hIndex : letI : T2Space m.carrier := m.marking.t2Space; HasBorderedQuadraticIndex m.carrier)
    (D : PuncturedEndAtlas B) (t r : D.Index → ℝ)
    (ht : ∀ i, 0 < t i) (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1) :
    let P := puncturedOpens (m.markImage A)
    let K := puncturedEndCut D r
    let L := puncturedEndCut D t
    let f' (i : D.Index) := (puncturedEndChart D.cap D.embedding i).symm
    letI : Finite D.Index := D.index_finite
    letI : Fintype D.Index := Fintype.ofFinite _
    letI : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
    ∀ (J : C(L, P)) (_hJ : Injective J)
      (U : D.Index → Set ℂ) (_hU : ∀ i, IsOpen (U i))
      (_hUd : ∀ i, U i ⊆ unitDiscPuncturedOpen)
      (_hUcircle : ∀ i, sphere (0 : ℂ) (r i) ⊆ U i)
      (hIn : ∀ i, MapsTo (f' i) (U i) (interior L))
      (b : D.Index → ℂ → P) (_hb : ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z)
      (_hEq : ∀ i z (hz : z ∈ U i), b i z = J ⟨f' i z, interior_subset (hIn i hz)⟩)
      [MeasurableSpace P] [BorelSpace P]
      (_a : P) {q : P → ℂ → ℂ} (_hq : IsHolQuadDiff q) (_hfin : quadDiffNorm q ≠ ⊤) (_hne : q ≠ 0)
      (w : D.Index → C(Circle, {z : ℂ // z ≠ 0})) (o : D.Index → ℤ) (_hOrd : ∀ i, -1 ≤ o i)
      (_hTurn : ∀ i, nonzeroLoopDegree (w i) = o i + 2)
      (_hEval : ∀ i z, (w i z : ℂ) = pbQD q (b i) ((r i : ℂ) * (z : ℂ)) ((r i : ℂ) * (z : ℂ)) *
        (Complex.I * ((r i : ℂ) * (z : ℂ))) ^ 2),
      let J₀ : C(L, S) := (m.marking.symm : C(m.carrier, S)).comp ((ContinuousMap.subtypeVal P).comp J)
      let C := J₀ '' ((Subtype.val : L → B) ⁻¹' K)
      ∃ (core : CollaredBorderedCore (I := D.Index) A C)
        (T : Set (PunctureFilling D.cap)) (F : ClosedDiscFilling D.Index (PunctureFilling D.cap) T)
        (H : T ≃ₜ C) (V : Divisor S),
        IsCompact C ∧
        (∀ x ∈ frontier C, ∀ W ∈ 𝓝 x, ∃ W' ∈ 𝓝 x, W' ⊆ W ∧ IsPreconnected (W' \ C)) ∧
        (∀ i (x : T), (x : PunctureFilling D.cap) ∈ F.boundary i ↔
          (H x : S) ∈ range (fun z => (core.boundary i z : S))) ∧
        (∀ i z, (core.boundary i z : S) = J₀ (placedEndCircle D t r ht htr hr i z)) ∧
        (∀ x, V x < 0 → x ∈ A) ∧
        (∀ i, o i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ)) ∧
        (∀ (i : D.Index) (d : ℂ → S), ContinuousOn d (closedBall 0 1) →
          InjOn d (closedBall 0 1) → IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) C →
          d '' sphere 0 1 = range (fun z => (core.boundary i z : S)) →
          o i + 2 = 2 + ∑ x ∈ V.support.filter (fun z => z ∈ d '' ball 0 1), V x) := by
  intro P K L f' J hJ U hU hUd hUcircle hIn b hb hEq _ _ a q hq hfin hne w o ho hW hEval J₀ C
  let : T2Space m.carrier := m.marking.t2Space
  let : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  let : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  let : Finite D.Index := D.index_finite
  let : Fintype D.Index := Fintype.ofFinite _
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let : CompactSpace (PunctureFilling D.cap) := D.compact_filling
  let J' : C(L, m.carrier) := (ContinuousMap.subtypeVal P).comp J
  have hJ' : Injective J' := Subtype.val_injective.comp hJ
  have hJ'₀ : Injective J₀ := m.marking.symm.injective.comp hJ'
  have hMark (x : L) : J' x ∉ m.markImage A := (J x).2
  have hMark₀ (x : L) : J₀ x ∉ A := by
    intro hx
    exact hMark x (by simpa [J₀, J'] using (m.mem_markImage A (J₀ x)).2 hx)
  have hPos : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s < r i :=
    Filter.eventually_all.2 fun i => Iio_mem_nhds ((ht i).trans (htr i))
  obtain ⟨s, hs, hsSmall⟩ := Metric.eventually_nhds_iff_ball.1 hPos
  have hsBall : s / 2 ∈ ball (0 : ℝ) s := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hs).le]
    exact half_lt_self hs
  have hs' (i : D.Index) : s / 2 ≤ r i := (hsSmall _ hsBall i).le
  obtain ⟨core, T, F, H, hC, hSide, hMatch, hBoundary⟩ :=
    exists_filling_and_collaredCore_of_stable_placement D.cap D.embedding D.disjoint t r ht hr htr
      (half_pos hs) hs' A J₀ hJ'₀ hMark₀
  obtain ⟨core', _, _, _, _, _, _, hBoundary'⟩ :=
    exists_filling_and_collaredCore_of_stable_placement D.cap D.embedding D.disjoint t r ht hr htr
      (half_pos hs) hs' (m.markImage A) J' hJ' hMark
  have hImage : m.marking '' C = J' '' ((Subtype.val : L → B) ⁻¹' K) := by
    show m.marking '' (J₀ '' ((Subtype.val : L → B) ⁻¹' K)) = _
    rw [← image_comp]
    exact congrArg (fun f : L → m.carrier => f '' ((Subtype.val : L → B) ⁻¹' K))
      (funext fun x => m.marking.apply_symm_apply (J' x))
  have hγ (i : D.Index) (z : Circle) : core'.boundary i z = b i ((r i : ℂ) * (z : ℂ)) := by
    have h := (placedEndCircle_chart_eq D t r ht htr hr i J (b i) (hUcircle i)
      ((hIn i).mono subset_rfl interior_subset) (hEq i)).1 z
    exact Subtype.ext ((hBoundary' i z).trans (congrArg Subtype.val h))
  have hγ' (i : D.Index) (z : Circle) : core'.boundary i z = m.puncturedMarking A (core.boundary i z) := by
    apply Subtype.ext
    change _ = m.marking (core.boundary i z)
    rw [hBoundary i z, hBoundary' i z]
    exact (m.marking.apply_symm_apply _).symm
  have hCirc (i : D.Index) (z : Circle) : (r i : ℂ) * (z : ℂ) ∈ U i := by
    apply hUcircle i
    rw [← range_complex_mul_circle ((ht i).trans (htr i))]
    exact mem_range_self z
  choose P' hR hChart using fun i => exists_holomorphicCapBoundary_of_placed_round_chart D t r ht htr hr i
    J' hJ' (hU i) (hUd i) (hIn i) (hCirc i) (b i) (hb i)
    (fun z hz => congrArg Subtype.val (hEq i z hz)) (core'.boundary i) (hγ i)
  have hEval' (i : D.Index) (z : Circle) : (w i z : ℂ) = (P' i).tangentValue q z := by
    rw [HolomorphicCapBoundary.tangentValue, hR i, hChart i]
    exact hEval i z
  obtain ⟨V, hV, hBound, hDisk⟩ := exists_divisor_and_transported_order_bounds_for_placed_caps
    hg m hIndex hImage.symm core' P' core.boundary hγ' a hq hfin hne w hEval' o ho hW
  exact ⟨core, T, F, H, V, hC, hSide, hMatch, hBoundary, hV, hBound, hDisk⟩

end Thurston
