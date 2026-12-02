module

public import Thurston.Levy.BasedStableCoverAtlasTower
public import Thurston.Levy.StableCoverAtlasSubsequence
public import Thurston.Levy.CommonAlignedFiniteCoverLimits
public import Thurston.Levy.BufferedTowerLimits

@[expose] public section

/-! # The common finite aligned limits of a buffered marked tower -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A single subsequence retains the nonzero aligned chart limits,
stabilizes all the based regular covers and gives the finite global
covering tower and its limiting differentials. -/
theorem exists_finite_stable_tower_of_retained_buffered_sheets
    {B : Type*} [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {b : B} [Countable (FundamentalGroup B b)] {J : Type*} [Preorder J] [Finite J] (j₀ : J)
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : J → ℕ → Type*} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)] [∀ j n, SecondCountableTopology (Y j n)]
    [∀ j n, Nonempty (Y j n)] [∀ j n, MeasurableSpace (Y j n)] [∀ j n, BorelSpace (Y j n)]
    (E : StableConformalPlacements (X := X) b)
    (p : (j : J) → (n : ℕ) → Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (hpd : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j n) y)
    (hInj : ∀ n, Injective (p j₀ n))
    (e : (j : J) → (n : ℕ) → p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (P : ∀ n {i j : J}, i ≤ j → C(Y j n, Y i n))
    (hP : ∀ n {i j : J} (h : i ≤ j), p i n ∘ P n h = p j n)
    (hP₀ : ∀ n {i j : J} (h : i ≤ j), P n h (e j n) = (e i n : Y i n))
    (q : (j : J) → (n : ℕ) → Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hNorm : ∀ j n, quadDiffNorm (q j n) ≤ C)
    (s : (j : J) → (n : ℕ) → ℂ → Y j n) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hs : ∀ j n,
      let D := ball (chartAt ℂ b b) R
      s j n (chartAt ℂ b b) = (e j n : Y j n) ∧
        (∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j n) z) ∧ InjOn (s j n) D ∧
        EqOn (p j n ∘ s j n) (E.chart n b) D)
    {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ j, ∀ᶠ n in atTop,
      ε ≤ (quadAreaMeasure (q j n)).real (s j n '' ball (chartAt ℂ b b) r))
    (hLoss : ∀ j (z : ℂ) (δ : ℝ), 0 < δ → closedBall z δ ⊆ ball (chartAt ℂ b b) R →
      Tendsto (fun n => ∫ w in ball z δ,
        ‖pbQD (q j n) (s j n) w w‖ -
          quadraticProjection (pbQD (q j₀ n) (s j₀ n) w w) (pbQD (q j n) (s j n) w w))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (H : J → Subgroup (FundamentalGroup B b))
      (A : (j : J) → StableCoverAtlas (E.alongSubsequence σ hσ) (H j) (fun n => p j (σ n)))
      (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
      (Q : B → ℂ → ℂ) (R : (j : J) → SubgroupQuotient b (H j) → ℂ → ℂ) (c : J → ℝ),
      Antitone H ∧ H j₀ = ⊤ ∧ IsHolQuadDiff Q ∧ Q ≠ 0 ∧ quadDiffNorm Q ≤ C ∧
      (∀ {i j : J} (h : i ≤ j), IsCoveringMap (L h) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (L h) ∧
        L h (SubgroupQuotient.basepoint b (H j)) = SubgroupQuotient.basepoint b (H i) ∧
        subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j)) ∧
      ∀ j,
        (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) ∧
        (∀ᶠ n in atTop, ∃ hb : b ∈ (A j).U 0, (A j).placedSection n 0 ⟨b, hb⟩ = (e j (σ n) : Y j (σ n))) ∧
        IsHolQuadDiff (R j) ∧ R j ≠ 0 ∧ quadDiffNorm (R j) ≤ C ∧ 0 < c j ∧
        (∀ i, TendstoLocallyUniformlyOn
          (fun n z => pbQD (q j (σ n)) ((A j).chart n i) z z) (R j ((A j).a i)) atTop
          (chartAt ℂ ((A j).a i) '' (A j).W i)) ∧
        let G := subgroupQuotientProj b (H j)
        (∀ y, ∀ z ∈ pbDom G univ y, R j y z = (c j : ℂ) * pbQD Q G y z) ∧
          ∀ x : B, (G ⁻¹' {x}).Finite := by
  obtain ⟨u, V, hu, hV, hMul⟩ := exists_common_aligned_limits_of_buffered_tower j₀
    (fun n j => q j n) (fun n j => hq j n) hC (fun n j => hNorm j n)
    (fun n j => s j n) hrR (fun n j => (hs j n).2.1) (fun n j => (hs j n).2.2.1)
    hε hMass hLoss
  choose c hc hAlign using hMul
  let E₀ := E.alongSubsequence u hu
  obtain ⟨v, hv, H, A, L, hH, hH₀, hL, hA⟩ := exists_based_stableCoverAtlas_tower j₀ E₀
    (fun j n => p j (u n)) (fun j n => hp j (u n)) (fun j n => hpd j (u n))
    (fun n => hInj (u n)) (fun j n => e j (u n)) (fun n {i j} h => P (u n) h)
    (fun n {i j} h => hP (u n) h) (fun n {i j} h => hP₀ (u n) h)
  let E₁ := E₀.alongSubsequence v hv
  let σ₁ := u ∘ v
  have hRet (j : J) : ∀ᶠ n in atTop,
      s j (σ₁ n) (chartAt ℂ b b) = (e j (σ₁ n) : Y j (σ₁ n)) ∧
      ContinuousOn (s j (σ₁ n)) (ball (chartAt ℂ b b) R) ∧
      EqOn (p j (σ₁ n) ∘ s j (σ₁ n)) (E₁.chart n b) (ball (chartAt ℂ b b) R) :=
    Eventually.of_forall fun n => ⟨(hs j (σ₁ n)).1,
      fun z hz => ((hs j (σ₁ n)).2.1 z hz).continuousAt.continuousWithinAt,
      (hs j (σ₁ n)).2.2.2⟩
  have hV₁ (j : J) : TendstoLocallyUniformlyOn
      (fun n z => pbQD (q j (σ₁ n)) (s j (σ₁ n)) z z) (V j) atTop (ball (chartAt ℂ b b) R) :=
    tendstoLocallyUniformlyOn_comp_strictMono (hV j).2.1 hv
  obtain ⟨z, hz, hne⟩ := (hV j₀).2.2.2
  have hRpos : 0 < R := hr.trans hrR
  obtain ⟨w, Q, Rlim, hw, hQ, hQne, hQnorm, hR⟩ := exists_common_aligned_finite_cover_limits j₀ E₁ H hH₀
    (fun j n => p j (σ₁ n)) (fun j n => hp j (σ₁ n)) A (fun j n => e j (σ₁ n))
    (fun j => (hA j).1) (fun j => (hA j).2) (fun j n => q j (σ₁ n))
    (fun j n => hq j (σ₁ n)) (fun _ => C) (fun _ => hC) (fun j n => hNorm j (σ₁ n))
    (fun j n => s j (σ₁ n)) hRpos hRet V c hV₁ (hV j₀).1
    ⟨z, closedBall_subset_ball hrR hz, hne⟩ hc hAlign
  let σ := σ₁ ∘ w
  have hσ : StrictMono σ := hu.comp (hv.comp hw)
  let A' (j : J) : StableCoverAtlas (E.alongSubsequence σ hσ) (H j) (fun n => p j (σ n)) :=
    (A j).alongSubsequence w hw
  refine ⟨σ, hσ, H, A', (fun {_ _} h => L h), Q, Rlim, c, hH, hH₀, hQ, hQne, hQnorm,
    (fun {_ _} h => hL h), fun j => ?_⟩
  obtain ⟨hRj, hRn, hRnorm, hRL, hRa⟩ := hR j
  exact ⟨(hA j).1, hw.tendsto_atTop.eventually (hA j).2, hRj, hRn, hRnorm, hc j, hRL, hRa⟩

end Thurston

