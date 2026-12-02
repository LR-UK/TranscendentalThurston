module

public import Thurston.Levy.ActualRegularBufferedTower
public import Thurston.Levy.AlignedStableTowerWithBase

@[expose] public section

/-! # The aligned finite covers on the actual marked ray -/

open Set Filter Function Metric Topology MeasureTheory SurfaceDynamics LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

universe u

/-- A retained deepest inverse sheet and a retained base chart on the
same ray give the whole aligned stable tower, with the untreated base
retained as its own level. -/
theorem exists_aligned_tower_of_retained_marked_sheets
    {S B : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [T2Space B] [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ω B] {b : B} [Countable (FundamentalGroup B b)]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → ℕ → MarkedStructure S) (k : ℕ) (hM : ∀ n, IsPullbackChain f (M n) k)
    (x : ∀ n j, puncturedOpens ((M n j).markImage A))
    [∀ n j, SecondCountableTopology (puncturedOpens ((M n j).markImage A))]
    [∀ n j, Nonempty (puncturedOpens ((M n j).markImage A))]
    [∀ n j, MeasurableSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n j, BorelSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n j, MeasurableSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    [∀ n j, BorelSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    (E : StableConformalPlacements (X := fun n => puncturedOpens ((M n 0).markImage A)) b)
    (q : ∀ n, puncturedOpens ((M n 0).markImage A) → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (ζ : ∀ n, puncturedOpens ((M n k).markImage A) → ℂ → ℂ) (hζ : ∀ n, IsHolQuadDiff (ζ n))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hNorm : ∀ n, quadDiffNorm (ζ n) ≤ C) (hNorm₀ : ∀ n, quadDiffNorm (q n) ≤ C)
    (β : ∀ n, ℂ → puncturedOpens ((M n k).markImage A))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    let U := ball (chartAt ℂ b b) R
    let W := ball (chartAt ℂ b b) r
    let Pₙ (n : ℕ) := puncturedCompMap f (M n) A k (x n 0)
    let Vₙ (n : ℕ) := puncturedRegularRayDomain f A (M n) k (x n 0) (q n)
    let δ (n : ℕ) := (quadDiffNorm (ζ n)).toReal -
      ∫ y in Vₙ n, liftedQuadraticPhase (q n) (ζ n) (Pₙ n) (Vₙ n) y ∂quadAreaMeasure (ζ n)
    (∀ n, E.chart n b (chartAt ℂ b b) = E.place n ⟨b, E.base_mem n⟩ ∧
      (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart n b) z) ∧ InjOn (E.chart n b) U) →
    (∀ n, MapsTo (β n) U (puncturedCompositeDomain f (M n) A k) ∧ InjOn (β n) U ∧
      (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (β n) z) ∧ EqOn (Pₙ n ∘ β n) (E.chart n b) U) →
    (∀ᶠ n in atTop, ε₀ ≤ (quadAreaMeasure (q n)).real (E.chart n b '' W)) →
    (∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (ζ n)).real (β n '' W)) →
    Tendsto δ atTop (𝓝 0) →
    let I := Set.Iic k
    let X (n : ℕ) : Type u := puncturedOpens ((M n 0).markImage A)
    let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) hf (M n) j
    let π (j : I) (n : ℕ) : C(Y j n, X n) :=
      ⟨fun y => puncturedCompMap f (M n) A j (x n 0) y,
        (isCoveringMap_puncturedCompMap hf hs hA (M n) j (x n 0)).continuous⟩
    let T (n : ℕ) {i j : I} (h : i ≤ j) : C(Y j n, Y i n) :=
      markedPuncturedIterateBetween hf hs hA (M n) h
    let J := WithBot I
    let Y' := CoverTowerWithBase X Y
    let p' (j : J) (n : ℕ) := CoverTowerWithBase.projection π j n
    ∃ (η : ∀ j n, Y j n → ℂ → ℂ) (a : ∀ j n, π j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
      (ξ : ∀ (j : I) n, puncturedOpens ((M n j).markImage A) → ℂ → ℂ),
      let e' : ∀ (j : J) n, p' j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩} :=
        WithBot.recBotCoe (fun n => ⟨E.place n ⟨b, E.base_mem n⟩, rfl⟩) a
      let q' : ∀ (j : J) n, Y' j n → ℂ → ℂ := WithBot.recBotCoe q η
      (∀ n {i j : I} (h : i ≤ j), T n h (a j n) = (a i n : Y i n)) ∧
      (∀ j n, IsHolQuadDiff (η j n)) ∧
      (∀ j n, IsHolQuadDiff (ξ j n) ∧ quadDiffNorm (ξ j n) ≤ C ∧ η j n = liftQDHol (ξ j n) (Subtype.val : Y j n → _)) ∧
      (∀ j, ∀ᶠ n in atTop, ξ j n ≠ 0) ∧
      ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (H : J → Subgroup (FundamentalGroup B b))
        (A' : (j : J) → StableCoverAtlas (E.alongSubsequence σ hσ) (H j) (fun n => p' j (σ n)))
        (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
        (Q : B → ℂ → ℂ) (D : (j : J) → SubgroupQuotient b (H j) → ℂ → ℂ) (c : J → ℝ),
        Antitone H ∧ H ⊥ = ⊤ ∧ IsHolQuadDiff Q ∧ Q ≠ 0 ∧ quadDiffNorm Q ≤ C ∧
        (∀ {i j : J} (h : i ≤ j), IsCoveringMap (L h) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (L h) ∧
          L h (SubgroupQuotient.basepoint b (H j)) = SubgroupQuotient.basepoint b (H i) ∧
          subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j)) ∧
        ∀ j,
          (A' j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) ∧
          (∀ᶠ n in atTop, ∃ hb : b ∈ (A' j).U 0, (A' j).placedSection n 0 ⟨b, hb⟩ = (e' j (σ n) : Y' j (σ n))) ∧
          IsHolQuadDiff (D j) ∧ D j ≠ 0 ∧ quadDiffNorm (D j) ≤ C ∧ 0 < c j ∧
          (∀ i, TendstoLocallyUniformlyOn
            (fun n z => pbQD (q' j (σ n)) ((A' j).chart n i) z z) (D j ((A' j).a i)) atTop
            (chartAt ℂ ((A' j).a i) '' (A' j).W i)) ∧
          let G := subgroupQuotientProj b (H j)
          (∀ y, ∀ z ∈ pbDom G univ y, D j y z = (c j : ℂ) * pbQD Q G y z) ∧
            ∀ y : B, (G ⁻¹' {y}).Finite := by
  intro U W Pₙ Vₙ δ hE hβ hBase hMass hLoss I X Y π T J Y' p'
  let c := chartAt ℂ b b
  have hc : c ∈ U := mem_ball_self (hr.trans hrR)
  have hWU : W ⊆ U := ball_subset_ball hrR.le
  obtain ⟨η, s, a, ξ, ha, hη, hArea, hDef, hξ⟩ := exists_actual_marked_regular_buffered_tower
    hf hs hA M k hM x q hq ζ hζ (fun n => ne_top_of_le_ne_top hC (hNorm n))
    β (fun n => E.chart n b) isOpen_ball measurableSet_ball hWU hc
    (fun n => (hβ n).2.2.1) (fun n => (hβ n).2.1) (fun n => (hE n).2.1)
    (fun n => (hβ n).1) (fun n => (hβ n).2.2.2) (fun n => (hE n).2.2) hε hMass hLoss
  have heq (n : ℕ) : E.chart n b c = E.place n ⟨b, E.base_mem n⟩ := (hE n).1
  let a' (j : I) (n : ℕ) : π j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩} :=
    ⟨a j n, (a j n).2.trans (heq n)⟩
  let (j : I) (n : ℕ) : Nonempty (Y j n) := ⟨a' j n⟩
  let (j : I) (n : ℕ) : SecondCountableTopology (Y j n) := inferInstance
  let (j : I) (n : ℕ) : MeasurableSpace (Y j n) :=
    inferInstanceAs (MeasurableSpace (puncturedCompositeOpen (A := A) hf (M n) (j : ℕ)))
  let (j : I) (n : ℕ) : BorelSpace (Y j n) :=
    inferInstanceAs (BorelSpace (puncturedCompositeOpen (A := A) hf (M n) (j : ℕ)))
  have hData (j : I) (n : ℕ) : IsHolQuadDiff (ξ j n) ∧ quadDiffNorm (ξ j n) ≤ C ∧
      η j n = liftQDHol (ξ j n) (Subtype.val : Y j n → _) :=
    ⟨(hξ j n).1, (hξ j n).2.1.trans (hNorm n), (hξ j n).2.2⟩
  have hNonzero (j : I) : ∀ᶠ n in atTop, ξ j n ≠ 0 := by
    filter_upwards [hArea j] with n hAreal
    intro hn
    have hη₀ : η j n = 0 := (hData j n).2.2.trans (hn ▸ liftQDHol_zero _)
    have hZero : quadAreaMeasure (η j n) univ = 0 := by
      rw [quadAreaMeasure_univ (hη j n).1, hη₀, ft_quadDiffNorm_zero]
    have hMeasure : quadAreaMeasure (η j n) (s j n '' W) = 0 :=
      le_antisymm ((measure_mono (subset_univ _)).trans_eq hZero) bot_le
    change ε / 2 ≤ (quadAreaMeasure (η j n) (s j n '' W)).toReal at hAreal
    rw [hMeasure, ENNReal.toReal_zero] at hAreal
    exact (half_pos hε).not_ge hAreal
  refine ⟨η, a', ξ, ha, fun j n => (hη j n).1, hData, hNonzero, ?_⟩
  have hpc (j : I) (n : ℕ) : IsCoveringMap (π j n) :=
    isCoveringMap_puncturedCompMap hf hs hA (M n) j (x n 0)
  have hpd (j : I) (n : ℕ) (y : Y j n) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (π j n) y :=
    mdifferentiable_puncturedCompositeOpen_projection hf hs hA
      (fun i hi => hM n i (hi.trans_le j.2)) (x n 0) y
  have hT (n : ℕ) {i j : I} (h : i ≤ j) : (π i n).comp (T n h) = π j n :=
    ContinuousMap.ext fun y => congrFun (puncturedCompMap_comp_markedPuncturedIterateBetween
      hf hs hA (M n) (x n 0) h) y
  have hAnchor (n : ℕ) {i j : I} (h : i ≤ j) : T n h (a' j n) = (a' i n : Y i n) := ha n h
  have hηNorm (j : I) (n : ℕ) : quadDiffNorm (η j n) ≤ C := ((hη j n).2.1).trans (hNorm n)
  have hηChart (j : I) (n : ℕ) : s j n c = (a' j n : Y j n) ∧
      (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j n) z) ∧ InjOn (s j n) U ∧
      EqOn (π j n ∘ s j n) (E.chart n b) U := (hη j n).2.2
  apply exists_aligned_stable_tower_with_raw_base E π hpc hpd a' T hT hAnchor q hq η
    (fun j n => (hη j n).1) hC hηNorm hNorm₀ s hr hrR hηChart hE
    (lt_min hε₀ (half_pos hε))
  · intro j
    exact (hArea j).mono fun _ hn => (min_le_right _ _).trans hn
  · exact hBase.mono fun _ hn => (min_le_left _ _).trans hn
  · intro j z ρ _ hρ
    exact hDef j (ball z ρ) measurableSet_ball (ball_subset_closedBall.trans hρ)

end Thurston
