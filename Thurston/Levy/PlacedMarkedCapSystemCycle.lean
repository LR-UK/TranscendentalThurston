module

public import Thurston.Levy.MarkedPlacedTerminalCap
public import Thurston.Levy.PlacedCoverCapLoops
public import Thurston.Levy.ActualCapMarkedDisjointness
public import Thurston.Levy.ActualPlacedCapTowerCycle
public import Thurston.Levy.CoverTowerWithBase
public import TauCeti.Topology.Covering.Homeomorph

@[expose] public section

/-! # From the placed marked cap system to the actual Lévy cycle -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

/-- A tower of any depth supplies the marked Lévy extraction below level N
once that level has an essential cap of bounded order. -/
theorem hasLevyCycle_of_sampled_placed_marked_cap_system_and_terminal
    {S B : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] {b : B}
    {f : LocalMap S} {A : Finset S} {g r : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f)
    (k : ℕ) (hk : r * (1 + Nat.log 2 (4 * g + A.card - 2)) ≤ k)
    (hPack : CurveClassPackingBound A r)
    (M : ℕ → ℕ → MarkedStructure S) (x : ∀ n j, puncturedOpens ((M n j).markImage A))
    (σ : ℕ → ℕ) (m₀ : ℕ → MarkedStructure S) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hDist : ∀ n j, MarkedStructure.teichDist (A : Set S) (M (σ n) j) (m₀ j) ≤ t n)
    (G F : SimpleClass A → ℝ≥0∞) {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤)
    (hV : ∀ n j, normSq (M (σ n) j) G ≤ C₀ * ENNReal.ofReal (Real.exp (-(2 * t n))))
    (hH : ∀ j, normSq (m₀ j) F ≠ ⊤)
    (q₀ : ∀ n, puncturedOpens ((M n 0).markImage A) → ℂ → ℂ)
    (hq₀ : ∀ n, IsHolQuadDiff (q₀ n))
    (hLength : ∀ n, HasRegularRayLengthBound (M (σ n) 0) (q₀ (σ n)) (t n) G F) :
    let D₀ := 4 * g + A.card - 2
    let N := r * (1 + Nat.log 2 D₀)
    let I := Set.Iic k
    let J := Fin (k + 2)
    let X (n : ℕ) : Type u := puncturedOpens ((M n 0).markImage A)
    let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) h.continuous (M n) j
    let π₀ (j : I) (n : ℕ) : C(Y j n, X n) :=
      ⟨fun y => puncturedCompMap f (M n) A j (x n 0) y,
        (isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M n) j (x n 0)).continuous⟩
    let L₀ (n : ℕ) {i j : I} (hij : i ≤ j) : C(Y j n, Y i n) :=
      markedPuncturedIterateBetween h.continuous h.singularValues h.forward (M n) hij
    let idx : J → WithBot I := withBotIicLevel k
    let Y' (j : J) (n : ℕ) : Type u := CoverTowerWithBase X Y (idx j) n
    let π (j : J) (n : ℕ) : C(Y' j (σ n), X (σ n)) := CoverTowerWithBase.projection π₀ (idx j) (σ n)
    let step (n : ℕ) (j : Fin (k + 1)) : C(Y' j.succ (σ n), Y' j.castSucc (σ n)) :=
      CoverTowerWithBase.between π₀ L₀ (σ n) (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))
    let actual (j : Fin (N + 1)) : J :=
      ⟨j + 1, by
        have hk' : N ≤ k := hk
        have hj := j.isLt
        omega⟩
    ∀ (η : ∀ j n, Y j n → ℂ → ℂ),
      let q : ∀ j n, Y' j (σ n) → ℂ → ℂ := fun j n =>
        (WithBot.recBotCoe q₀ η : ∀ j n, CoverTowerWithBase X Y j n → ℂ → ℂ) (idx j) (σ n)
      ∀ (P : StableConformalPlacements (X := fun n => X (σ n)) b) (D : PuncturedEndAtlas B) (_Dends : StableComponentEnds P D)
        (H : J → Subgroup (FundamentalGroup B b))
        (p : ∀ j : Fin (k + 1), SubgroupQuotient b (H j.succ) → SubgroupQuotient b (H j.castSucc))
        (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ) (_hQ : ∀ j, IsHolQuadDiff (Q j))
        (C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) p Q)
        (E : PlacedCoverCapSystem P D H p Q C (fun j n => π j n) (fun n j => step n j) q),
        (∀ n, IsPullbackChain f (M (σ n)) k) →
        (∀ᶠ n in atTop, ∃ i : (C.atlas (actual (Fin.last N))).Index,
          let γ := (markedRegularOpenToOriginal h.continuous h.forward (M (σ n)) N).comp
            (E.loop (actual (Fin.last N)) i n)
          IsEssentialLoop γ ∧ ¬ IsPeripheralLoop A γ ∧ C.order (actual (Fin.last N)) i + 2 ≤ D₀) →
        HasLevyCycle h.forward := by
  intro D₀ N I J X Y π₀ L₀ idx Y' π step actual η q P D Dends H p Q hQ C E hM hTerm
  let (n j : ℕ) : T2Space (M n j).carrier := (M n j).marking.t2Space
  let (j : J) (n : ℕ) : T2Space (Y' j (σ n)) := inferInstanceAs (T2Space (CoverTowerWithBase X Y (idx j) (σ n)))
  let bStep : Fin (k + 1) := 0
  let lower (j : Fin N) : Fin (k + 1) :=
    ⟨j + 1, by
      have hk' : N ≤ k := hk
      have hj := j.isLt
      omega⟩
  have hπ (j : J) (n : ℕ) : IsCoveringMap (π j n) := by
    cases j using Fin.cases with
    | zero => exact IsCoveringMap.id
    | succ j => exact isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M (σ n)) j (x (σ n) 0)
  have hπHol (j : J) (n : ℕ) (y : Y' j (σ n)) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (π j n) y := by
    cases j using Fin.cases with
    | zero => exact mdifferentiableAt_id
    | succ j =>
      exact mdifferentiable_puncturedCompositeOpen_projection h.continuous h.singularValues h.forward
        (fun l hl => hM n l (hl.trans_le (Nat.lt_succ_iff.mp j.isLt))) (x (σ n) 0) y
  let γ (n : ℕ) (j : Fin (N + 1)) (i : (C.atlas (actual j)).Index) : C(Circle, puncturedOpens A) :=
    (markedRegularOpenToOriginal h.continuous h.forward (M (σ n)) j).comp (E.loop (actual j) i n)
  have hγSimple : ∀ᶠ n in atTop, ∀ j i, IsSimpleLoop (γ n j i) := by
    filter_upwards [E.eventually_loop_simple] with n hn j i
    exact ((inclusion_injective (f.regularIterateDomain_subset_compl h.forward j)).comp
      (markedPuncturedRegularIterateEquiv h.continuous h.forward (M (σ n)) j).symm.injective).comp
      (hn (actual j) i)
  have hγLift : ∀ᶠ n in atTop, ∀ (j : Fin N) (i : (C.atlas (actual j.succ)).Index),
      ∃ L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (γ n j.castSucc (C.parent (lower j) i)),
        (regularDomainInclusion h.forward 1).comp L.loop = γ n j.succ i ∧ L.degree = C.degree (lower j) i := by
    filter_upwards [E.eventually_step_power, E.eventually_loop_simple] with n hn hs j i
    exact exists_original_closedCircleLift_of_marked_adjacent_power h.continuous h.singularValues h.forward
      (M (σ n)) j (E.loop (actual j.castSucc) (C.parent (lower j) i) n) (E.loop (actual j.succ) i n)
      (hs (actual j.succ) i) (C.degree_pos (lower j) i) (hn (lower j) i)
  have hγMod (j : Fin (N + 1)) (i : (C.atlas (actual j)).Index) :
      Tendsto (fun n => markedMod A (M (σ n) j) (γ n j i)) atTop (𝓝 ⊤) := by
    have hT := E.loop_modulus_tendsto Dends hπ hπHol (actual j) i (fun n =>
      (ContinuousMap.subtypeVal _ : C(puncturedCompositeOpen (A := A) h.continuous (M (σ n)) j, puncturedOpens ((M (σ n) j).markImage A))))
      (fun _ => Subtype.val_injective) (fun _ _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact hT.congr' (Eventually.of_forall fun n =>
      (markedMod_of_marked_regular_open_loop h.continuous h.forward (M (σ n)) j (E.loop (actual j) i n)).symm)
  have hBaseEq (i : (C.atlas (actual 0)).Index) :
      ∀ᶠ n in atTop, (E.loop 0 (C.parent bStep i) n : C(Circle, X (σ n))) =
        ((M (σ n) 0).puncturedMarking A : C(puncturedOpens A, X (σ n))).comp (γ n 0 i) := by
    have hStep (n : ℕ) (z : puncturedCompositeOpen (A := A) h.continuous (M (σ n)) 0) :
        step n bStep z = (z : X (σ n)) :=
      congrFun (puncturedCompositeOpen_projection_zero h.continuous h.forward (M (σ n)) (x (σ n) 0)) z
    have hEvent (n : ℕ) (hP : ∀ z, step n bStep (E.loop (actual 0) i n z) =
        E.loop 0 (C.parent bStep i) n (circlePower (C.degree bStep i : ℤ) z))
        (hi : Injective (E.loop (actual 0) i n)) : C.degree bStep i = 1 := by
      apply eq_one_of_injective_circlePower (C.degree_pos bStep i)
      intro z w hz
      apply hi
      apply Subtype.val_injective
      exact (hStep n _).symm.trans ((hP z).trans ((congrArg (E.loop 0 (C.parent bStep i) n) hz).trans
        ((hP w).symm.trans (hStep n _))))
    filter_upwards [E.eventually_step_power, E.eventually_loop_simple] with n hn hi
    have hd := hEvent n (hn bStep i) (hi (actual 0) i)
    apply ContinuousMap.ext
    intro z
    have hz := hn bStep i z
    rw [hd] at hz
    have he := congrFun (puncturedMarking_comp_markedRegularOpenToOriginal h.continuous h.forward (M (σ n)) 0)
      (E.loop (actual 0) i n z)
    have hs : circlePower (1 : ℤ) z = z := zpow_one z
    exact ((hs ▸ hz).symm.trans (hStep n _)).trans he.symm
  have hDis (j : Fin (N + 1)) (i : (C.atlas (actual j)).Index) (i₀ : (C.atlas (actual 0)).Index) :
      ∀ᶠ n in atTop, IsEssentialLoop (γ n j i) → ¬ IsPeripheralLoop A (γ n j i) →
        loopInt (γ n j i) (γ n 0 i₀) = 0 := by
    obtain ⟨a, d, δ, hδ, hCross⟩ := E.eventually_loop_crossing_bound (0 : J) (C.parent bStep i₀) (fun n => hq₀ (σ n)) (hQ 0)
    have hEq : ∀ᶠ n in atTop, UnorientedHomotopic (E.loop 0 (C.parent bStep i₀) n)
        (((M (σ n) 0).puncturedMarking A : C(puncturedOpens A, X (σ n))).comp (γ n 0 i₀)) :=
      (hBaseEq i₀).mono fun n hn => Or.inl (by rw [hn]; exact ContinuousMap.Homotopic.refl _)
    have hs := eventually_cap_disjoint_of_crossing_and_modulus hg hex (m₀ j) (fun n => M (σ n) j) (fun n => M (σ n) 0)
      t (Eventually.of_forall ht) (Eventually.of_forall fun n => hDist n j) G F hC₀
      (Eventually.of_forall fun n => hV n j) (hH j) (fun n => q₀ (σ n)) (Eventually.of_forall hLength)
      (fun n => γ n j i) (fun n => γ n 0 i₀) (E.loop 0 (C.parent bStep i₀)) hEq hδ hCross (hγMod j i)
    filter_upwards [hs, hγSimple] with n hn hs' hEss hPer
    exact hn (hs' j i) hEss hPer
  let Φ (j : Fin (N + 1)) := (C.atlas (actual j)).Index
  let (j : Fin (N + 1)) : Finite (Φ j) := (C.atlas (actual j)).index_finite
  have hAllDis := Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun (i : Φ j) =>
    Filter.eventually_all.2 fun (i₀ : Φ 0) => hDis j i i₀
  exact hasLevyCycle_of_eventual_placed_cap_tower hg hex h.continuous h.singularValues h.forward hPack (fun n => M (σ n)) (fun n => x (σ n)) Φ
    (fun j i => C.parent (lower j) i) (fun j i => C.order (actual j) i) (fun j i => C.degree (lower j) i)
    γ (fun n j hj => hM n j (hj.trans_le hk)) hγSimple hTerm hAllDis hγLift
    (fun j i => C.order_ge (actual j) i) (fun j i => C.order_power (lower j) i)

/-- A placed finite aligned cap system on a marked pullback ray yields
a degree-one cycle for the original map. Its terminal essentiality
uses the ambient differential and its comparison uses the untreated
base ray's flat metric. -/
theorem hasLevyCycle_of_sampled_placed_marked_cap_system
    {S B : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] {b : B}
    {f : LocalMap S} {A : Finset S} {g r : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3))
    (h : PullbackHyp (A : Set S) f)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hPack : CurveClassPackingBound A r)
    (M : ℕ → ℕ → MarkedStructure S) (x : ∀ n j, puncturedOpens ((M n j).markImage A))
    (σ : ℕ → ℕ) (m₀ : ℕ → MarkedStructure S) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hDist : ∀ n j, MarkedStructure.teichDist (A : Set S) (M (σ n) j) (m₀ j) ≤ t n)
    (G F : SimpleClass A → ℝ≥0∞) {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤)
    (hV : ∀ n j, normSq (M (σ n) j) G ≤ C₀ * ENNReal.ofReal (Real.exp (-(2 * t n))))
    (hH : ∀ j, normSq (m₀ j) F ≠ ⊤)
    (q₀ : ∀ n, puncturedOpens ((M n 0).markImage A) → ℂ → ℂ)
    (hq₀ : ∀ n, IsHolQuadDiff (q₀ n))
    (hLength : ∀ n, HasRegularRayLengthBound (M (σ n) 0) (q₀ (σ n)) (t n) G F) :
    let D₀ := 4 * g + A.card - 2
    let N := r * (1 + Nat.log 2 D₀)
    let k := N + 1
    let I := Set.Iic k
    let J := Fin (N + 3)
    let X (n : ℕ) : Type u := puncturedOpens ((M n 0).markImage A)
    let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) h.continuous (M n) j
    let π₀ (j : I) (n : ℕ) : C(Y j n, X n) :=
      ⟨fun y => puncturedCompMap f (M n) A j (x n 0) y,
        (isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M n) j (x n 0)).continuous⟩
    let L₀ (n : ℕ) {i j : I} (hij : i ≤ j) : C(Y j n, Y i n) :=
      markedPuncturedIterateBetween h.continuous h.singularValues h.forward (M n) hij
    let idx : J → WithBot I := withBotIicLevel k
    let Y' (j : J) (n : ℕ) : Type u := CoverTowerWithBase X Y (idx j) n
    let π (j : J) (n : ℕ) : C(Y' j (σ n), X (σ n)) := CoverTowerWithBase.projection π₀ (idx j) (σ n)
    let step (n : ℕ) (j : Fin (N + 2)) : C(Y' j.succ (σ n), Y' j.castSucc (σ n)) :=
      CoverTowerWithBase.between π₀ L₀ (σ n) (monotone_withBotIicLevel k (Fin.castSucc_le_succ j))
    let _upper : J := Fin.last (N + 2)
    let _terminal : J := (Fin.last (N + 1)).castSucc
    let _actual (j : Fin (N + 1)) : J := j.castSucc.succ
    ∀ (η : ∀ j n, Y j n → ℂ → ℂ)
      (ξ : ∀ n, puncturedOpens ((M (σ n) N).markImage A) → ℂ → ℂ)
      (_hξ : ∀ n, IsHolQuadDiff (ξ n)) (_hξfin : ∀ n, quadDiffNorm (ξ n) ≠ ⊤)
      (_hξne : ∀ᶠ n in atTop, ξ n ≠ 0)
      (_hξη : ∀ n, η ⟨N, Nat.le_succ N⟩ (σ n) = liftQDHol (ξ n) (Subtype.val : Y ⟨N, Nat.le_succ N⟩ (σ n) → _)),
      let q : ∀ j n, Y' j (σ n) → ℂ → ℂ := fun j n =>
        (WithBot.recBotCoe q₀ η : ∀ j n, CoverTowerWithBase X Y j n → ℂ → ℂ) (idx j) (σ n)
      ∀ (P : StableConformalPlacements (X := fun n => X (σ n)) b) (D : PuncturedEndAtlas B) (_Dends : StableComponentEnds P D)
        (H : J → Subgroup (FundamentalGroup B b))
        (p : ∀ j : Fin (N + 2), SubgroupQuotient b (H j.succ) → SubgroupQuotient b (H j.castSucc))
        (_hp : ∀ j, IsCoveringMap (p j))
        (_hFin : ∀ j y, (p j ⁻¹' {y}).Finite)
        (_hG : ∀ j : Fin (N + 2), subgroupQuotientProj b (H j.castSucc) ∘ p j =
          subgroupQuotientProj b (H j.succ))
        (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ) (_hQ : ∀ j, IsHolQuadDiff (Q j))
        (C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) p Q)
        (_E : PlacedCoverCapSystem P D H p Q C (fun j n => π j n) (fun n j => step n j) q),
        (∀ n, IsPullbackChain f (M (σ n)) k) →
        (∀ n, HasBorderedQuadraticIndex (M (σ n) N).carrier) →
        HasLevyCycle h.forward := by
  intro D₀ N k I J X Y π₀ L₀ idx Y' π step upper terminal actual η ξ hξ hξfin hξne hξη q
    P D Dends H p hp hFin hG Q hQ C E hM hIndex
  let iTerm : I := ⟨N, Nat.le_succ N⟩
  let tStep : Fin (N + 2) := Fin.last (N + 1)
  let Φ (j : Fin (N + 1)) := (C.atlas (actual j)).Index
  let γ (n : ℕ) (j : Fin (N + 1)) (i : Φ j) : C(Circle, puncturedOpens A) :=
    (markedRegularOpenToOriginal h.continuous h.forward (M (σ n)) j).comp (E.loop (actual j) i n)
  have hTerm : ∀ᶠ n in atTop, ∃ i : Φ (Fin.last N),
      IsEssentialLoop (γ n (Fin.last N) i) ∧ ¬ IsPeripheralLoop A (γ n (Fin.last N) i) ∧
        C.order terminal i + 2 ≤ D₀ := by
    filter_upwards [E.placed_embedding, E.step_placement, E.chart_hol, E.windings, hξne] with n hEmb hStep hHol hW hne
    let K := puncturedEndCut (C.atlas terminal) (C.radius terminal)
    let L := puncturedEndCut (C.atlas terminal) (C.buffer terminal)
    let U := puncturedEndCut (C.atlas upper) (C.buffer upper)
    let f' := p tStep
    let v := SubgroupQuotient.basepointFiber b (H upper)
    let inner : SubgroupQuotient b (H upper) := v
    let : Finite (C.atlas upper).Index := (C.atlas upper).index_finite
    let : T2Space (PunctureFilling (C.atlas upper).cap) := (C.atlas upper).hausdorff_filling
    have hK : b ∈ interior (puncturedEndCut D (fun _ => C.baseRadius)) := C.base_mem
    have hIn : f' inner ∈ interior K := by
      have hEq : subgroupQuotientProj b (H terminal) (f' inner) = b :=
        (congrFun (hG tStep) inner).trans v.2
      dsimp only [K]
      rw [← C.base_preimage_radius terminal]
      apply preimage_interior_subset_interior_preimage (isCoveringMap_subgroupQuotientProj b (H terminal)).continuous
      change subgroupQuotientProj b (H terminal) (f' inner) ∈ interior (puncturedEndCut D (fun _ => C.baseRadius))
      rwa [hEq]
    let y₀ : f' ⁻¹' interior K := ⟨inner, hIn⟩
    have hSub : f' ⁻¹' interior K ⊆ U := by
      change (p tStep) ⁻¹' interior (puncturedEndCut (C.atlas terminal) (C.radius terminal)) ⊆ _
      rw [C.step_preimage_radius tStep]
      exact interior_subset.trans (punctured_core_subset_interior_of_smaller_radii
        (C.atlas upper).cap (C.atlas upper).embedding (C.atlas upper).disjoint
        (fun l => (C.radii upper l).1) (fun l => (C.radii upper l).2.2)
        (fun l => (C.radii upper l).2.1) |>.trans interior_subset)
    have hPL : MapsTo f' U L := fun z hz => (hStep tStep ⟨z, hz⟩).choose
    have hComp (z : U) : step n tStep (E.placement upper n z) = E.placement terminal n ⟨f' (z : SubgroupQuotient b (H upper)), hPL z.2⟩ :=
      (hStep tStep z).choose_spec
    choose w hw hEval using hW terminal
    let : MeasurableSpace (puncturedOpens ((M (σ n) N).markImage A)) := borel _
    let : BorelSpace (puncturedOpens ((M (σ n) N).markImage A)) := ⟨rfl⟩
    obtain ⟨i, hi, hp', hBound⟩ := exists_essential_cap_in_marked_placed_target hg hex hthree h hIslands
      (M (σ n)) N (hIndex n) (C.atlas terminal) (C.buffer terminal) (C.radius terminal)
      (fun l => (C.radii terminal l).1) (fun l => (C.radii terminal l).2.1) (fun l => (C.radii terminal l).2.2)
      (E.placement terminal n) (hEmb terminal).injective f' (hp tStep) (hFin tStep)
      U (C.buffer_pathConnected upper) hSub (E.placement upper n) hPL hComp
      (E.U terminal) (E.U_open terminal) (E.U_disc terminal) (E.U_sphere terminal) (E.inside terminal)
      (fun i => E.chart terminal i n) (hHol terminal) (fun i z hz => E.chart_eq terminal i n z hz)
      (x (σ n) N) (hξ n) (hξfin n) hne w (C.order terminal) (C.order_ge terminal) hw
      (fun i z => (hEval i z).trans (congrArg
        (fun ηₙ : Y' terminal (σ n) → ℂ → ℂ => pbQD ηₙ (E.chart terminal i n)
          ((C.radius terminal i : ℂ) * (z : ℂ)) ((C.radius terminal i : ℂ) * (z : ℂ)) *
            (Complex.I * ((C.radius terminal i : ℂ) * (z : ℂ))) ^ 2) (hξη n))) (C.four_poles terminal) y₀
    exact ⟨i, hi, hp', by dsimp [D₀]; omega⟩
  exact hasLevyCycle_of_sampled_placed_marked_cap_system_and_terminal hg hex h k (Nat.le_succ N)
    hPack M x σ m₀ t ht hDist G F hC₀ hV hH q₀ hq₀ hLength η P D Dends H p Q hQ C E hM hTerm

end Thurston
