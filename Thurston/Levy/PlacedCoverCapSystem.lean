module

public import Thurston.Levy.StableCoverCapSystem
public import Thurston.Levy.ActualPlacedCapFamilies
public import Thurston.Levy.PlacedEndCirclePower

@[expose] public section

/-! # Placing the common cut systems and their boundary circles -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u v

/-- The actual placements of a reference cap system, including exact
adjacent powers and the winding of every placed collar. -/
structure PlacedCoverCapSystem
    {N : ℕ} {B : Type u} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : Fin (N + 1) → ℕ → Type v} [∀ j n, TopologicalSpace (Y j n)]
    [∀ j n, ChartedSpace ℂ (Y j n)] [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    {b : B} (P : StableConformalPlacements (X := X) b) (D : PuncturedEndAtlas B)
    (H : Fin (N + 1) → Subgroup (FundamentalGroup B b))
    (p : ∀ j : Fin N, SubgroupQuotient b (H j.succ) → SubgroupQuotient b (H j.castSucc))
    (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ)
    (C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) p Q)
    (π : ∀ j n, Y j n → X n)
    (p' : ∀ n (j : Fin N), Y j.succ n → Y j.castSucc n)
    (q : ∀ j n, Y j n → ℂ → ℂ) where
  placement : ∀ j n, C(puncturedEndCut (C.atlas j) (C.buffer j), Y j n)
  placed_embedding : ∀ᶠ n in atTop, ∀ j, IsClosedEmbedding (placement j n)
  base_placement : ∀ᶠ n in atTop,
    ∃ h : puncturedEndCut D (fun _ => C.baseRadius / 2) ⊆ P.core n,
      ∀ j (x : puncturedEndCut (C.atlas j) (C.buffer j)), π j n (placement j n x) =
        P.place n ⟨subgroupQuotientProj b (H j) x, h (by
          change (x : SubgroupQuotient b (H j)) ∈ subgroupQuotientProj b (H j) ⁻¹'
            puncturedEndCut D (fun _ => C.baseRadius / 2)
          rw [C.base_preimage_buffer j]
          exact x.2)⟩
  step_placement : ∀ᶠ n in atTop, ∀ (j : Fin N) (x : puncturedEndCut (C.atlas j.succ) (C.buffer j.succ)),
    ∃ hx : p j x ∈ puncturedEndCut (C.atlas j.castSucc) (C.buffer j.castSucc),
      p' n j (placement j.succ n x) = placement j.castSucc n ⟨p j x, hx⟩
  U : ∀ j, (C.atlas j).Index → Set ℂ
  U_open : ∀ j i, IsOpen (U j i)
  U_disc : ∀ j i, U j i ⊆ unitDiscPuncturedOpen
  U_sphere : ∀ j i, sphere (0 : ℂ) (C.radius j i) ⊆ U j i
  inside : ∀ j i, MapsTo (puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).symm
    (U j i) (interior (puncturedEndCut (C.atlas j) (C.buffer j)))
  chart : ∀ j, (C.atlas j).Index → ∀ n, ℂ → Y j n
  chart_eq : ∀ j i n z (hz : z ∈ U j i), chart j i n z = placement j n
    ⟨(puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).symm z, interior_subset (inside j i hz)⟩
  chart_hol : ∀ᶠ n in atTop, ∀ j i z, z ∈ U j i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chart j i n) z
  coeff_limit : ∀ j i, ∃ V : Set ℂ, IsOpen V ∧ sphere (0 : ℂ) (C.radius j i) ⊆ V ∧ V ⊆ U j i ∧
    TendstoLocallyUniformlyOn (fun n z => pbQD (q j n) (chart j i n) z z)
      (fun z => pbQD (Q j) (puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).symm z z) atTop V
  windings : ∀ᶠ n in atTop, ∀ j i, ∃ w : C(Circle, {z : ℂ // z ≠ 0}),
    nonzeroLoopDegree w = C.order j i + 2 ∧
    ∀ z : Circle, (w z : ℂ) = pbQD (q j n) (chart j i n)
      ((C.radius j i : ℂ) * (z : ℂ)) ((C.radius j i : ℂ) * (z : ℂ)) *
      (Complex.I * ((C.radius j i : ℂ) * (z : ℂ))) ^ 2

/-- Construct the placed system from the single aligned cover atlas.
The actual maps and the limiting projections commute on the larger
cut, so all its smaller end circles keep the same sheet. -/
theorem exists_placedCoverCapSystem
    {N : ℕ} {B : Type u} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : Fin (N + 1) → ℕ → Type v} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, T2Space (Y j n)]
    [∀ j n, ChartedSpace ℂ (Y j n)] [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    {b : B} (P : StableConformalPlacements (X := X) b)
    (D : PuncturedEndAtlas B) (Dends : StableComponentEnds P D)
    (H : Fin (N + 1) → Subgroup (FundamentalGroup B b)) [∀ j, T2Space (SubgroupQuotient b (H j))]
    (π : ∀ j n, Y j n → X n) (hπ : ∀ j n, IsCoveringMap (π j n))
    (hπHol : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (π j n) y)
    (A : (j : Fin (N + 1)) → StableCoverAtlas P (H j) (π j))
    (e : ∀ j n, π j n ⁻¹' {P.place n ⟨b, P.base_mem n⟩})
    (ha : ∀ j, (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)))
    (hA : ∀ j, ∀ᶠ n in atTop, ∃ h : b ∈ (A j).U 0,
      (A j).placedSection n 0 ⟨b, h⟩ = (e j n : Y j n))
    (hFin : ∀ j x, (subgroupQuotientProj b (H j) ⁻¹' {x}).Finite)
    (L : ∀ {i j : Fin (N + 1)}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
    (hL : ∀ {i j : Fin (N + 1)} (h : i ≤ j), subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j))
    (hL₀ : ∀ {i j : Fin (N + 1)} (h : i ≤ j),
      L h (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) =
        (SubgroupQuotient.basepointFiber b (H i) : SubgroupQuotient b (H i)))
    (T : ∀ n {i j : Fin (N + 1)}, i ≤ j → C(Y j n, Y i n))
    (hT : ∀ n {i j : Fin (N + 1)} (h : i ≤ j), π i n ∘ T n h = π j n)
    (hT₀ : ∀ n {i j : Fin (N + 1)} (h : i ≤ j), T n h (e j n) = (e i n : Y i n))
    (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ) (hQ : ∀ j, IsHolQuadDiff (Q j))
    (q : ∀ j n, Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    (hLim : ∀ j i, TendstoLocallyUniformlyOn
      (fun n z => pbQD (q j n) ((A j).chart n i) z z) (Q j ((A j).a i)) atTop
        (chartAt ℂ ((A j).a i) '' (A j).W i)) :
    let p (j : Fin N) := L (Fin.castSucc_le_succ j)
    let p' (n : ℕ) (j : Fin N) := T n (Fin.castSucc_le_succ j)
    ∀ C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) (fun j => p j) Q,
      Nonempty (PlacedCoverCapSystem P D H (fun j => p j) Q C π (fun n j => p' n j) q) := by
  intro p p' C
  let K := puncturedEndCut D (fun _ => C.baseRadius / 2)
  let G (j : Fin (N + 1)) := subgroupQuotientProj b (H j)
  let L' (j : Fin (N + 1)) := puncturedEndCut (C.atlas j) (C.buffer j)
  let J (j : Fin (N + 1)) : L' j ≃ₜ (G j ⁻¹' K) := Homeomorph.setCongr (C.base_preimage_buffer j).symm
  have hConn (j : Fin (N + 1)) : IsPreconnected (G j ⁻¹' K) := by
    rw [C.base_preimage_buffer j]
    exact (C.buffer_pathConnected j).isConnected.isPreconnected
  obtain ⟨U, hf, F, g, hU, hP, hg, hHol, hLim', hW⟩ :=
    exists_actual_placed_cap_families P H π hπ hπHol A e ha hA hFin L hL hL₀ T hT hT₀
      C.base_compact (interior_subset C.base_buffer_mem) hConn Dends q hq Q hQ hLim
      C.atlas C.buffer C.radius (fun j i => (C.radii j i).1) (fun j i => (C.radii j i).2.1)
      (fun j i => (C.radii j i).2.2) C.root C.totalDegree C.totalDegree_pos C.totalPower
      C.base_preimage_buffer C.turning C.turning_coeff
  let F' (j : Fin (N + 1)) (n : ℕ) : C(L' j, Y j n) := (F j n).comp (J j : C(L' j, G j ⁻¹' K))
  have hI (j : Fin (N + 1)) (i : (C.atlas j).Index) :
      MapsTo (puncturedEndChart (C.atlas j).cap (C.atlas j).embedding i).symm
        (U j i) (interior (L' j)) := by
    dsimp only [L']
    rw [← C.base_preimage_buffer j]
    exact (hU j i).2.2.2
  refine ⟨{
    placement := F'
    placed_embedding := hP.mono fun n hn j => (hn.1 j).comp (J j).isClosedEmbedding
    base_placement := hP.mono fun n hn => ?_
    step_placement := hP.mono fun n hn j x => ?_
    U := U
    U_open := fun j i => (hU j i).1
    U_disc := fun j i => (hU j i).2.1
    U_sphere := fun j i => (hU j i).2.2.1
    inside := hI
    chart := g
    chart_eq := fun j i n z hz => hg j i n z hz
    chart_hol := hHol
    coeff_limit := hLim'
    windings := hW.mono fun n hn j i => (hn j i).imp fun w hw => ⟨hw.1.trans (C.turning_order j i), hw.2⟩ }⟩
  · obtain ⟨h, he⟩ := hn.2.1
    exact ⟨h, fun j x => he j (J j x)⟩
  · let x' := J j.succ x
    obtain he := hn.2.2 (Fin.castSucc_le_succ j) x'
    have hx : p j x ∈ L' j.castSucc := by
      dsimp only [L']
      rw [← C.base_preimage_buffer j.castSucc]
      change G j.castSucc (p j x) ∈ K
      rw [show G j.castSucc (p j x) = G j.succ x from congrFun (hL (Fin.castSucc_le_succ j)) _]
      exact x'.2
    exact ⟨hx, he⟩

end Thurston
