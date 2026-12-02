module

public import Thurston.Levy.PlacedMarkedCapSystemCycle
public import Thurston.Levy.AlignedMarkedRetainedTower
public import Thurston.Levy.RetainedRayBufferedArea
public import Thurston.Levy.StableComponentCoveringTopology

@[expose] public section

/-! # The retained normalized ray produces the marked cap system -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

/-- The angular defect on a regular domain, measured with the intrinsic
area of the ambient differential. -/
def retainedSheetAngularDefect
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : X → ℂ → ℂ) (ζ : Y → ℂ → ℂ) (P : Y → X) (V : Set Y) : ℝ :=
  (quadDiffNorm ζ).toReal - ∫ z in V, liftedQuadraticPhase q ζ P V z ∂quadAreaMeasure ζ

set_option maxHeartbeats 2000000 in
/-- A retained actual deepest sheet with vanishing angular defect
gives the finite stable cap tower and hence a Lévy cycle. -/
theorem hasLevyCycle_of_retained_stable_marked_ray
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {g r : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3))
    (h : PullbackHyp (A : Set S) f)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hPack : CurveClassPackingBound A r)
    (M : ℝ → ℕ → MarkedStructure S) (m₀ : ℕ → MarkedStructure S)
    (x : ∀ t j, puncturedOpens ((M t j).markImage A))
    [∀ (t : ℝ) (j : ℕ), Nonempty (puncturedOpens ((M t j).markImage A))]
    [μ : ∀ (t : ℝ) (j : ℕ), MeasurableSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), BorelSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), SecondCountableTopology (puncturedOpens ((M t j).markImage A))]
    (G F : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (q : ∀ t, puncturedOpens ((M t 0).markImage A) → ℂ → ℂ) (hq : ∀ t, IsHolQuadDiff (q t))
    (hLength : ∀ t ≥ 0, HasRegularRayLengthBound (M t 0) (q t) t G F)
    (hDist : ∀ t ≥ 0, ∀ j, MarkedStructure.teichDist (A : Set S) (M t j) (m₀ j) ≤ t)
    (hV : ∀ t ≥ 0, ∀ j, normSq (M t j) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hH : ∀ j, normSq (m₀ j) F ≠ ⊤)
    (hIndex : ∀ t j, HasBorderedQuadraticIndex (M t j).carrier)
    (k : ℕ) (hk : k = r * (1 + Nat.log 2 (4 * g + A.card - 2)) + 1)
    (hM : ∀ t, IsPullbackChain f (M t) k)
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
    HasLevyCycle h.forward := by
  subst k
  let D := 4 * g + A.card - 2
  let N := r * (1 + Nat.log 2 D)
  let k := N + 1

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
  let J := Fin (N + 3)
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
  let p (j : Fin (N + 2)) := L' (Fin.castSucc_le_succ j)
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
  have hp (j : Fin (N + 2)) : IsCoveringMap (p j) := (hL (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))).1
  have hPi (j : Fin (N + 2)) : G' j.castSucc ∘ p j = G' j.succ :=
    (hL (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))).2.2.2
  have hPfin (j : Fin (N + 2)) (x : SubgroupQuotient R.b (H' j.castSucc)) : (p j ⁻¹' {x}).Finite :=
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
  let iTerm : I := ⟨N, Nat.le_succ N⟩
  let time (n : ℕ) := R.time (σ n)
  exact hasLevyCycle_of_sampled_placed_marked_cap_system hg hex hthree h hIslands hPack
    M' x' σ m₀ time (fun n => R.time_nonneg (σ n))
    (fun n => hDist _ (R.time_nonneg (σ n))) G F hC (fun n => hV _ (R.time_nonneg (σ n))) hH
    q' (fun n => hq _) (fun n => hLength _ (R.time_nonneg (σ n)))
    η (fun n => ξ iTerm (σ n)) (fun n => (hξ iTerm (σ n)).1)
    (fun n => ne_top_of_le_ne_top hC' (hξ iTerm (σ n)).2.1)
    (hσ.tendsto_atTop.eventually (hξne iTerm)) (fun n => (hξ iTerm (σ n)).2.2)
    P' R.ends Dends H' (fun j => p j) hp hPfin hPi B' (fun j => (hA (idx j)).2.2.1)
    K W (fun n => hM _) (fun n => hIndex _ _)

end Thurston
