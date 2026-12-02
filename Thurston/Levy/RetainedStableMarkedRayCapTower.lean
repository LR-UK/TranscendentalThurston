module

public import Thurston.Levy.RetainedStableMarkedRayCycle
public import Thurston.Levy.AlignedMarkedRetainedTower
public import Thurston.Levy.RetainedRayBufferedArea
public import Thurston.Levy.StableComponentCoveringTopology

@[expose] public section

/-! # The placed cap system of an arbitrary retained marked tower -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

set_option maxHeartbeats 2000000 in
/-- Construct the placed aligned cap system at an arbitrary finite
depth. The placed surfaces and adjacent cap powers depend only on
the retained chart and its vanishing angular defect. -/
theorem exists_placed_cap_tower_of_retained_stable_marked_ray
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} (h : PullbackHyp (A : Set S) f)
    (M : ℝ → ℕ → MarkedStructure S) (x : ∀ t j, puncturedOpens ((M t j).markImage A))
    [∀ (t : ℝ) (j : ℕ), Nonempty (puncturedOpens ((M t j).markImage A))]
    [μ : ∀ (t : ℝ) (j : ℕ), MeasurableSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), BorelSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), SecondCountableTopology (puncturedOpens ((M t j).markImage A))]
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (q : ∀ t, puncturedOpens ((M t 0).markImage A) → ℂ → ℂ) (hq : ∀ t, IsHolQuadDiff (q t))
    (k : ℕ) (hM : ∀ t, IsPullbackChain f (M t) k)
    (ζ : ∀ t, puncturedOpens ((M t k).markImage A) → ℂ → ℂ) (hζ : ∀ t, IsHolQuadDiff (ζ t))
    (R : RetainedStableRayChart.{u, u, u}
      (fun t => puncturedCompositeDomain f (M t) A k)
      (fun t => puncturedCompMap f (M t) A k (x t 0))
      (fun t => quadAreaMeasure (q t)) (fun t => quadAreaMeasure (ζ t)))
    (hNorm : ∀ n, quadDiffNorm (ζ (R.time n)) ≤ C)
    (hUnit : ∀ n, quadDiffNorm (q (R.time n)) = 1)
    (hLoss : @Filter.Tendsto ℕ ℝ (fun n => retainedSheetAngularDefect (q (R.time n)) (ζ (R.time n))
      (puncturedCompMap f (M (R.time n)) A k (x (R.time n) 0))
      (puncturedRegularRayDomain f A (M (R.time n)) k (x (R.time n) 0) (q (R.time n)))) atTop (𝓝 0)) :
    letI := R.topo
    letI := R.charts
    letI := R.complex
    letI : LocallyPathConnectedSpace R.B := ChartedSpace.locallyPathConnectedSpace ℂ _
    letI : SemilocallySimplyConnectedSpace R.B := semilocallySimplyConnectedSpace_complex_surface _
    let M' (n : ℕ) (j : ℕ) := M (R.time n) j
    let x' (n : ℕ) (j : ℕ) := x (R.time n) j
    let I := Set.Iic k
    let J := Fin (k + 2)
    let X (n : ℕ) : Type u := puncturedOpens ((M' n 0).markImage A)
    let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) h.continuous (M' n) j
    let idx : J → WithBot I := withBotIicLevel k
    let π₀ (j : I) (n : ℕ) : C(Y j n, X n) :=
      ⟨fun y => puncturedCompMap f (M' n) A j (x' n 0) y,
        (isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M' n) j (x' n 0)).continuous⟩
    let step (n : ℕ) {i j : I} (hij : i ≤ j) : C(Y j n, Y i n) :=
      markedPuncturedIterateBetween h.continuous h.singularValues h.forward (M' n) hij
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (η : ∀ j n, Y j n → ℂ → ℂ)
      (ξ : ∀ (j : I) n, puncturedOpens ((M' n j).markImage A) → ℂ → ℂ)
      (H : J → Subgroup (FundamentalGroup R.B R.b))
      (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient R.b (H j), SubgroupQuotient R.b (H i)))
      (B : ∀ j, SubgroupQuotient R.b (H j) → ℂ → ℂ),
      let G (j : J) := subgroupQuotientProj R.b (H j)
      let p (j : Fin (k + 1)) (x : SubgroupQuotient R.b (H j.succ)) :=
        L (Fin.castSucc_le_succ j) x
      let T (n : ℕ) {i j : J} (hij : i ≤ j) :=
        CoverTowerWithBase.between π₀ step (σ n) (monotone_withBotIicLevel k hij)
      let q' (j : J) (n : ℕ) :=
        (WithBot.recBotCoe (fun n => q (R.time n)) η : ∀ j n, CoverTowerWithBase X Y j n → ℂ → ℂ) (idx j) (σ n)
      ∃ (K : StableCoverCapSystem R.b R.ends G p B)
        (_E : PlacedCoverCapSystem (R.placements.alongSubsequence σ hσ) R.ends H p B K
          (fun j n => CoverTowerWithBase.projection π₀ (idx j) (σ n))
          (fun n j x => T n (Fin.castSucc_le_succ j) x) q'),
        (∀ j n, IsHolQuadDiff (ξ j n) ∧ quadDiffNorm (ξ j n) ≤ max C 1 ∧
          η j n = liftQDHol (ξ j n) (Subtype.val : Y j n → _)) ∧
        (∀ j, ∀ᶠ n in atTop, ξ j n ≠ 0) ∧
        (∀ j, IsHolQuadDiff (B j)) ∧
        (∀ {i j : J} (hij : i ≤ j), IsCoveringMap (L hij) ∧
          L hij (SubgroupQuotient.basepoint R.b (H j)) = SubgroupQuotient.basepoint R.b (H i) ∧
          G i ∘ L hij = G j) := by
  dsimp only
  let := R.topo
  let := R.charts
  let := R.complex
  let := R.hausdorff
  let := R.connected
  let := R.secondCountable
  let : LocallyPathConnectedSpace R.B := ChartedSpace.locallyPathConnectedSpace ℂ _
  let : SemilocallySimplyConnectedSpace R.B := semilocallySimplyConnectedSpace_complex_surface _
  let : Countable (FundamentalGroup R.B R.b) := countable_fundamentalGroup_of_secondCountable_covering_space R.b
  let M' (n : ℕ) (j : ℕ) := M (R.time n) j
  let x' (n : ℕ) (j : ℕ) := x (R.time n) j
  let (n j : ℕ) : T2Space (M' n j).carrier := (M' n j).marking.t2Space
  let (n j : ℕ) : Nonempty (puncturedOpens ((M' n j).markImage A)) := ⟨x' n j⟩
  let (n j : ℕ) : SecondCountableTopology (puncturedOpens ((M' n j).markImage A)) :=
    ((M' n j).puncturedMarking A).symm.secondCountableTopology
  let (n j : ℕ) : MeasurableSpace (puncturedOpens ((M' n j).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((M (R.time n) j).markImage A)))
  let (n j : ℕ) : BorelSpace (puncturedOpens ((M' n j).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((M (R.time n) j).markImage A)))
  let (n j : ℕ) : MeasurableSpace (puncturedCompositeOpen (A := A) h.continuous (M' n) j) := borel _
  let (n j : ℕ) : BorelSpace (puncturedCompositeOpen (A := A) h.continuous (M' n) j) := ⟨rfl⟩
  let E := R.placements
  let radius := E.radius R.b
  have hR : 0 < radius := E.radius_pos R.b
  have hR' : 0 < 7 * radius / 8 := by positivity
  have hRlt : 7 * radius / 8 < radius := by linarith
  let C' := max C 1
  have hC' : C' ≠ ⊤ := max_lt (lt_top_iff_ne_top.2 hC) ENNReal.one_lt_top |>.ne
  let q' (n : ℕ) := q (R.time n)
  let ζ' (n : ℕ) := ζ (R.time n)
  have hMass := R.base_area_real_on_buffered_disc (fun n => by
    rw [quadAreaMeasure_univ (hq _), hUnit n]
    exact ENNReal.one_ne_top)
  obtain ⟨η, a, ξ, ha, hη, hξ, hξne, σ, hσ, H, A', L, Q, B, c, -, hRaw, hQ, -, -, hL, hA⟩ :=
    exists_aligned_tower_of_retained_marked_sheets h.continuous h.singularValues h.forward
      M' k (fun n => hM (R.time n)) x' E q' (fun n => hq _) ζ' (fun n => hζ _)
      hC' (fun n => (hNorm n).trans (le_max_left _ _))
      (fun n => (hUnit n).le.trans (le_max_right _ _)) R.β hR' hRlt R.baseMass_pos R.sheetMass_pos
      (fun n => ⟨(R.baseChart n).2.2, (R.baseChart n).1, (R.baseChart n).2.1⟩)
      (fun n => ⟨(R.sheetChart n).1, (R.sheetChart n).2.1, (R.sheetChart n).2.2.1, (R.sheetChart n).2.2.2.1⟩)
      (Eventually.of_forall hMass) (Eventually.of_forall fun n => (R.sheetChart n).2.2.2.2) hLoss
  let I := Set.Iic k
  let J := Fin (k + 2)
  let idx : J → WithBot I := withBotIicLevel k
  let X (n : ℕ) : Type u := puncturedOpens ((M' n 0).markImage A)
  let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) h.continuous (M' n) j
  let π₀ (j : I) (n : ℕ) : C(Y j n, X n) :=
    ⟨fun y => puncturedCompMap f (M' n) A j (x' n 0) y,
      (isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M' n) j (x' n 0)).continuous⟩
  let π (j : J) (n : ℕ) := CoverTowerWithBase.projection π₀ (idx j) (σ n)
  let T₀ (n : ℕ) {i j : I} (hij : i ≤ j) : C(Y j n, Y i n) :=
    markedPuncturedIterateBetween h.continuous h.singularValues h.forward (M' n) hij
  let T (n : ℕ) {i j : J} (hij : i ≤ j) :=
    CoverTowerWithBase.between π₀ T₀ (σ n) (monotone_withBotIicLevel k hij)
  let P' := E.alongSubsequence σ hσ
  let Dends := R.collarGeometry.alongSubsequence σ hσ
  let H' (j : J) := H (idx j)
  let L' {i j : J} (hij : i ≤ j) := L (monotone_withBotIicLevel k hij)
  let B' (j : J) := B (idx j)
  let G' (j : J) := subgroupQuotientProj R.b (H' j)
  let p (j : Fin (k + 1)) := L' (Fin.castSucc_le_succ j)
  let q'' (j : J) (n : ℕ) :=
    (WithBot.recBotCoe q' η : ∀ j n, CoverTowerWithBase X Y j n → ℂ → ℂ) (idx j) (σ n)
  let a' (j : J) (n : ℕ) : π j n ⁻¹' {P'.place n ⟨R.b, P'.base_mem n⟩} :=
    (WithBot.recBotCoe (fun n => ⟨E.place n ⟨R.b, E.base_mem n⟩, rfl⟩) a :
      ∀ j n, CoverTowerWithBase.projection π₀ j n ⁻¹' {E.place n ⟨R.b, E.base_mem n⟩}) (idx j) (σ n)
  let (j : J) (n : ℕ) : T2Space (CoverTowerWithBase X Y (idx j) (σ n)) := inferInstance
  let (j : J) : SecondCountableTopology (SubgroupQuotient R.b (H' j)) :=
    (isCoveringMap_subgroupQuotientProj R.b (H' j)).secondCountableTopology
  let (j : J) : MeasurableSpace (SubgroupQuotient R.b (H' j)) := borel _
  let (j : J) : BorelSpace (SubgroupQuotient R.b (H' j)) := ⟨rfl⟩
  have hπ (j : J) (n : ℕ) : IsCoveringMap (π j n) := by
    cases j using Fin.cases with
    | zero => exact IsCoveringMap.id
    | succ j => exact isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M' (σ n)) j (x' (σ n) 0)
  have hπHol (j : J) (n : ℕ) (y : CoverTowerWithBase X Y (idx j) (σ n)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (π j n) y := by
    cases j using Fin.cases with
    | zero => exact mdifferentiableAt_id
    | succ j =>
      exact mdifferentiable_puncturedCompositeOpen_projection h.continuous h.singularValues h.forward
        (fun l hl => hM _ l (hl.trans_le (Nat.lt_succ_iff.mp j.isLt))) (x' (σ n) 0) y
  have hπT (n : ℕ) {i j : J} (hij : i ≤ j) : π i n ∘ T n hij = π j n := by
    have hTπ (n : ℕ) {i j : I} (hij : i ≤ j) : (π₀ i n).comp (T₀ n hij) = π₀ j n :=
      ContinuousMap.ext fun y => congrFun (puncturedCompMap_comp_markedPuncturedIterateBetween
        h.continuous h.singularValues h.forward (M' n) (x' n 0) hij) y
    funext y
    exact congrArg (fun φ => φ y)
      (CoverTowerWithBase.projection_comp_between π₀ T₀ hTπ (σ n) (monotone_withBotIicLevel k hij))
  have hT₀ (n : ℕ) {i j : J} (hij : i ≤ j) : T n hij (a' j n) = (a' i n : CoverTowerWithBase X Y (idx i) (σ n)) := by
    cases i using Fin.cases with
    | zero => exact (a' j n).2
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ hij).elim
      | succ j =>
        have hNat : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_succ_le_succ (show (i : ℕ) + 1 ≤ (j : ℕ) + 1 from hij)
        exact ha (σ n) hNat
  have hRaw' : Injective (G' 0) := by
    dsimp [G', H', idx, withBotIicLevel]
    rw [hRaw, ← coe_subgroupQuotientTopHomeomorph]
    exact (subgroupQuotientTopHomeomorph R.b).injective
  have hBF (j : J) (x : R.B) : (G' j ⁻¹' {x}).Finite := (hA (idx j)).2.2.2.2.2.2.2.2 x
  have hp (j : Fin (k + 1)) : IsCoveringMap (p j) := (hL (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))).1
  have hPi (j : Fin (k + 1)) : G' j.castSucc ∘ p j = G' j.succ :=
    (hL (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))).2.2.2
  have hPfin (j : Fin (k + 1)) (x : SubgroupQuotient R.b (H' j.castSucc)) : (p j ⁻¹' {x}).Finite :=
    finite_fibres_of_comp_finite (π := G' j.castSucc) (hPi j ▸ hBF j.succ) x
  have hqh (j : J) (n : ℕ) : IsHolQuadDiff (q'' j n) := by
    cases j using Fin.cases with
    | zero => exact hq _
    | succ j => exact hη _ _
  obtain ⟨K⟩ := exists_stableCoverCapSystem R.b R.ends G'
    (fun j => isCoveringMap_subgroupQuotientProj R.b (H' j))
    (fun j x => ((contMDiff_limitingCoverProj R.b (H' j)).mdifferentiable (by decide)) x) hBF hRaw'
    (fun j => p j) hp (fun j x => ((hL (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))).2.1.mdifferentiable (by decide)) x)
    hPi (fun j => SubgroupQuotient.basepoint R.b (H' j)) hQ B' (fun j => (hA (idx j)).2.2.1)
    (fun j => ne_top_of_le_ne_top hC' (hA (idx j)).2.2.2.2.1)
    (fun j => (hA (idx j)).2.2.2.1) (fun j => c (idx j)) (fun j => (hA (idx j)).2.2.2.2.2.1)
    (fun j => (hA (idx j)).2.2.2.2.2.2.2.1)
  obtain ⟨W⟩ := exists_placedCoverCapSystem P' R.ends Dends H' (fun j n => π j n) hπ hπHol
    (fun j => A' (idx j)) a' (fun j => (hA (idx j)).1) (fun j => (hA (idx j)).2.1) hBF
    L' (fun hij => (hL (monotone_withBotIicLevel k hij)).2.2.2)
    (fun hij => by
      simpa only [SubgroupQuotient.basepointFiber_coe] using
        (hL (monotone_withBotIicLevel k hij)).2.2.1)
    T hπT hT₀ B' (fun j => (hA (idx j)).2.2.1) q'' hqh (fun j => (hA (idx j)).2.2.2.2.2.2.1) K
  exact ⟨σ, hσ, η, ξ, H', @L', B', K, W, hξ, hξne,
    (fun j => (hA (idx j)).2.2.1),
    (fun {i j} hij => let e := hL (monotone_withBotIicLevel k hij); ⟨e.1, e.2.2.1, e.2.2.2⟩)⟩

end Thurston
