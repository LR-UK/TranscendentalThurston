module

public import Thurston.Levy.CoverTowerWithBase
public import TauCeti.Topology.Covering.Homeomorph

@[expose] public section

/-! # The raw base differential and the actual intermediate covers on one subsequence -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

universe u v

/-- Adjoin the distinct untreated base coefficient to the pushed
differentials on the actual regular covers. -/
theorem exists_aligned_stable_tower_with_raw_base
    {B : Type u} [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {b : B} [Countable (FundamentalGroup B b)]
    {I : Type v} [Preorder I] [Finite I]
    {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {Y : I → ℕ → Type u} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)] [∀ j n, SecondCountableTopology (Y j n)]
    [∀ j n, Nonempty (Y j n)] [∀ j n, MeasurableSpace (Y j n)] [∀ j n, BorelSpace (Y j n)]
    (E : StableConformalPlacements (X := X) b)
    (p : ∀ j n, C(Y j n, X n)) (hp : ∀ j n, IsCoveringMap (p j n))
    (hpd : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j n) y)
    (e : ∀ j n, p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (P : ∀ n {i j : I}, i ≤ j → C(Y j n, Y i n))
    (hP : ∀ n {i j : I} (h : i ≤ j), (p i n).comp (P n h) = p j n)
    (hP₀ : ∀ n {i j : I} (h : i ≤ j), P n h (e j n) = (e i n : Y i n))
    (q₀ : (n : ℕ) → X n → ℂ → ℂ) (hq₀ : ∀ n, IsHolQuadDiff (q₀ n))
    (q : (j : I) → (n : ℕ) → Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hNorm : ∀ j n, quadDiffNorm (q j n) ≤ C)
    (hNorm₀ : ∀ n, quadDiffNorm (q₀ n) ≤ C)
    (s : (j : I) → (n : ℕ) → ℂ → Y j n) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hs : ∀ j n,
      let D := ball (chartAt ℂ b b) R
      s j n (chartAt ℂ b b) = (e j n : Y j n) ∧
        (∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j n) z) ∧ InjOn (s j n) D ∧
        EqOn (p j n ∘ s j n) (E.chart n b) D)
    (hs₀ : ∀ n,
      let D := ball (chartAt ℂ b b) R
      E.chart n b (chartAt ℂ b b) = E.place n ⟨b, E.base_mem n⟩ ∧
        (∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart n b) z) ∧ InjOn (E.chart n b) D)
    {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ j, ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (q j n)).real (s j n '' ball (chartAt ℂ b b) r))
    (hMass₀ : ∀ᶠ n in atTop, ε ≤
      (quadAreaMeasure (q₀ n)).real (E.chart n b '' ball (chartAt ℂ b b) r))
    (hLoss : ∀ j (z : ℂ) (δ : ℝ), 0 < δ → closedBall z δ ⊆ ball (chartAt ℂ b b) R →
      Tendsto (fun n => ∫ w in ball z δ,
        ‖pbQD (q j n) (s j n) w w‖ -
          quadraticProjection (pbQD (q₀ n) (E.chart n b) w w) (pbQD (q j n) (s j n) w w))
        atTop (𝓝 0)) :
    let J' := WithBot I
    let Y' := CoverTowerWithBase X Y
    let p' (j : J') (n : ℕ) := CoverTowerWithBase.projection p j n
    let e' : ∀ (j : J') n, p' j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩} :=
      WithBot.recBotCoe (fun n => ⟨E.place n ⟨b, E.base_mem n⟩, rfl⟩) e
    let q' : ∀ (j : J') n, Y' j n → ℂ → ℂ := WithBot.recBotCoe q₀ q
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (H : J' → Subgroup (FundamentalGroup B b))
      (A : (j : J') → StableCoverAtlas (E.alongSubsequence σ hσ) (H j) (fun n => p' j (σ n)))
      (L : ∀ {i j : J'}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
      (Q : B → ℂ → ℂ) (R : (j : J') → SubgroupQuotient b (H j) → ℂ → ℂ) (c : J' → ℝ),
      Antitone H ∧ H ⊥ = ⊤ ∧ IsHolQuadDiff Q ∧ Q ≠ 0 ∧ quadDiffNorm Q ≤ C ∧
      (∀ {i j : J'} (h : i ≤ j), IsCoveringMap (L h) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (L h) ∧
        L h (SubgroupQuotient.basepoint b (H j)) = SubgroupQuotient.basepoint b (H i) ∧
        subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j)) ∧
      ∀ j,
        (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) ∧
        (∀ᶠ n in atTop, ∃ hb : b ∈ (A j).U 0, (A j).placedSection n 0 ⟨b, hb⟩ = (e' j (σ n) : Y' j (σ n))) ∧
        IsHolQuadDiff (R j) ∧ R j ≠ 0 ∧ quadDiffNorm (R j) ≤ C ∧ 0 < c j ∧
        (∀ i, TendstoLocallyUniformlyOn
          (fun n z => pbQD (q' j (σ n)) ((A j).chart n i) z z) (R j ((A j).a i)) atTop
          (chartAt ℂ ((A j).a i) '' (A j).W i)) ∧
        let G := subgroupQuotientProj b (H j)
        (∀ y, ∀ z ∈ pbDom G univ y, R j y z = (c j : ℂ) * pbQD Q G y z) ∧
          ∀ x : B, (G ⁻¹' {x}).Finite := by
  intro J' Y' p' e' q'
  let s' : ∀ (j : J') n, ℂ → Y' j n := WithBot.recBotCoe (fun n => E.chart n b) s
  let P' := CoverTowerWithBase.between p P
  have hp' (j : J') : ∀ n, IsCoveringMap (p' j n) := by
    cases j using WithBot.recBotCoe with
    | bot => intro n; exact IsCoveringMap.id
    | coe i => exact hp i
  have hpd' (j : J') : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p' j n) y := by
    cases j using WithBot.recBotCoe with
    | bot => intro n y; exact mdifferentiableAt_id
    | coe i => exact hpd i
  have hP' (n) {i j : J'} (h : i ≤ j) : p' i n ∘ P' n h = p' j n :=
    congrArg DFunLike.coe (CoverTowerWithBase.projection_comp_between p P hP n h)
  have hP₀' (n) {i j : J'} (h : i ≤ j) : P' n h (e' j n) = (e' i n : Y' i n) := by
    cases i using WithBot.recBotCoe with
    | bot => exact (e' j n).2
    | coe i =>
      cases j using WithBot.recBotCoe with
      | bot => exact (WithBot.not_coe_le_bot i h).elim
      | coe j => exact hP₀ n (WithBot.coe_le_coe.1 h)
  have hq' (j : J') : ∀ n, IsHolQuadDiff (q' j n) := by
    cases j using WithBot.recBotCoe with
    | bot => exact hq₀
    | coe i => exact hq i
  have hNorm' (j : J') : ∀ n, quadDiffNorm (q' j n) ≤ C := by
    cases j using WithBot.recBotCoe with
    | bot => exact hNorm₀
    | coe i => exact hNorm i
  have hs' (j : J') (n : ℕ) :
      let D := ball (chartAt ℂ b b) R
      s' j n (chartAt ℂ b b) = (e' j n : Y' j n) ∧
        (∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s' j n) z) ∧ InjOn (s' j n) D ∧
        EqOn (p' j n ∘ s' j n) (E.chart n b) D := by
    cases j using WithBot.recBotCoe with
    | bot => exact ⟨(hs₀ n).1, (hs₀ n).2.1, (hs₀ n).2.2, fun _ _ => rfl⟩
    | coe i => exact hs i n
  have hMass' (j : J') : ∀ᶠ n in atTop, ε ≤
      (quadAreaMeasure (q' j n)).real (s' j n '' ball (chartAt ℂ b b) r) := by
    cases j using WithBot.recBotCoe with
    | bot => exact hMass₀
    | coe i => exact hMass i
  have hLoss' (j : J') (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hSub : closedBall z δ ⊆ ball (chartAt ℂ b b) R) :
      Tendsto (fun n => ∫ w in ball z δ,
        ‖pbQD (q' j n) (s' j n) w w‖ -
          quadraticProjection (pbQD (q' ⊥ n) (s' ⊥ n) w w) (pbQD (q' j n) (s' j n) w w))
        atTop (𝓝 0) := by
    cases j using WithBot.recBotCoe with
    | coe i => exact hLoss i z δ hδ hSub
    | bot =>
      have hSelf (v : ℂ) : quadraticProjection v v = ‖v‖ := by
        simpa only [one_mul, show quadraticProjection 1 1 = 1 by norm_num [quadraticProjection], mul_one]
          using quadraticProjection_mul 1 1 v
      simp only [hSelf, sub_self, integral_zero, tendsto_const_nhds]
  exact exists_finite_stable_tower_of_retained_buffered_sheets
    (⊥ : J') E (fun j n => p' j n) hp' hpd' (fun _ => injective_id)
    e' (fun n {i j} h => P' n h) (fun n {i j} h => hP' n h) (fun n {i j} h => hP₀' n h)
    q' hq' hC hNorm' s' hr hrR hs' hε hMass' hLoss'

end Thurston

