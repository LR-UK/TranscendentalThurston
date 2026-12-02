module

public import Thurston.Levy.StableAtlasSelectedSheet
public import Thurston.Levy.AlignedLimitingCoverFinite
public import Thurston.Analysis.BranchProjectionTransport

@[expose] public section

/-! # Retaining the positive aligned sheet in the global limiting differential -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
  {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
  {b : B} {H : Subgroup (FundamentalGroup B b)}
  {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}

/-- The global preferred coefficient is the limit of the original
mass-carrying branch, wherever the two chart domains overlap. -/
theorem StableCoverAtlas.eqOn_limit_of_selected_sheet
    (A : StableCoverAtlas E H p) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : A.a 0 = (SubgroupQuotient.basepointFiber b H : SubgroupQuotient b H))
    (hA : ∀ᶠ n in atTop, ∃ h : b ∈ A.U 0, A.placedSection n 0 ⟨b, h⟩ = (e n : Y n))
    (s : (n : ℕ) → ℂ → Y n) {r : ℝ} (hr : 0 < r) (hrA : r ≤ A.radius 0)
    (hs : ∀ᶠ n in atTop,
      let D := ball (chartAt ℂ b b) r
      s n (chartAt ℂ b b) = (e n : Y n) ∧ ContinuousOn (s n) D ∧
      EqOn (p n ∘ s n) (E.chart n b) D)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (Q L : ℂ → ℂ)
    (hQ : TendstoLocallyUniformlyOn (fun n z => pbQD (q (σ n)) (A.chart (σ n) 0) z z) Q atTop
      (chartAt ℂ (A.a 0) '' A.W 0))
    (hL : TendstoLocallyUniformlyOn (fun n z => pbQD (q (σ n)) (s (σ n)) z z) L atTop
      (ball (chartAt ℂ b b) r)) :
    EqOn Q L (ball (chartAt ℂ b b) r) := by
  let G := subgroupQuotientProj b H
  have hG : G (A.a 0) = b := (congrArg G ha).trans (SubgroupQuotient.basepointFiber b H).2
  have hDomain : chartAt ℂ (A.a 0) '' A.W 0 = ball (chartAt ℂ b b) (A.radius 0) := by
    have hR := A.round 0
    change _ = ball (chartAt ℂ (G (A.a 0)) (G (A.a 0))) (A.radius 0) at hR
    rwa [hG] at hR
  have h := A.eventually_base_chart_eq_selected_sheet hp e ha hA s hr hrA hs
  intro z hz
  apply tendsto_nhds_unique (hQ.tendsto_at (hDomain.symm ▸ ball_subset_ball hrA hz))
  apply (hL.tendsto_at hz).congr'
  filter_upwards [hσ.tendsto_atTop.eventually h] with n hn
  exact (pbQD_diagonal_congr_of_eventuallyEq (q := q (σ n))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hn)).symm

/-- When the selected branch carries a positive multiple of the
limiting base coefficient, the full limiting covering is finite. -/
theorem StableCoverAtlas.finite_of_selected_sheet_limit
    [PathConnectedSpace B] [SecondCountableTopology B] [IsManifold 𝓘(ℂ) ω B]
    (A : StableCoverAtlas E H p) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : A.a 0 = (SubgroupQuotient.basepointFiber b H : SubgroupQuotient b H))
    (hA : ∀ᶠ n in atTop, ∃ h : b ∈ A.U 0, A.placedSection n 0 ⟨b, h⟩ = (e n : Y n))
    (s : (n : ℕ) → ℂ → Y n) {r : ℝ} (hr : 0 < r) (hrA : r ≤ A.radius 0)
    (hs : ∀ᶠ n in atTop,
      let D := ball (chartAt ℂ b b) r
      s n (chartAt ℂ b b) = (e n : Y n) ∧ ContinuousOn (s n) D ∧
      EqOn (p n ∘ s n) (E.chart n b) D)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {Q : B → ℂ → ℂ} (hQ : IsHolQuadDiff Q) (hQn : Q ≠ 0)
    {R : SubgroupQuotient b H → ℂ → ℂ} (hR : IsHolQuadDiff R) (hfin : quadDiffNorm R ≠ ⊤)
    (L : ℂ → ℂ)
    (hRlim : TendstoLocallyUniformlyOn (fun n z => pbQD (q (σ n)) (A.chart (σ n) 0) z z)
      (R (A.a 0)) atTop (chartAt ℂ (A.a 0) '' A.W 0))
    (hL : TendstoLocallyUniformlyOn (fun n z => pbQD (q (σ n)) (s (σ n)) z z) L atTop
      (ball (chartAt ℂ b b) r))
    {c : ℝ} (hc : 0 < c)
    (hAlign : ∀ z ∈ ball (chartAt ℂ b b) r, L z = (c : ℂ) * Q b z) :
    let G := subgroupQuotientProj b H
    (∀ y, ∀ z ∈ pbDom G univ y, R y z = (c : ℂ) * pbQD Q G y z) ∧
      ∀ x : B, (G ⁻¹' {x}).Finite := by
  let G := subgroupQuotientProj b H
  have hG : G (A.a 0) = b := (congrArg G ha).trans (SubgroupQuotient.basepointFiber b H).2
  have hCentre : chartAt ℂ (A.a 0) (A.a 0) = chartAt ℂ b b := by
    rw [chartAt_limitingCover_apply]
    change chartAt ℂ (G (A.a 0)) (G (A.a 0)) = _
    rw [hG]
  have he := A.eqOn_limit_of_selected_sheet hp e ha hA s hr hrA hs q σ hσ (R (A.a 0)) L hRlim hL
  apply finite_limitingCover_of_aligned_preferred_coefficients hQ hQn hR hfin (A.a 0) hc
  rw [hCentre]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  change R (A.a 0) z = (c : ℂ) * Q (G (A.a 0)) z
  rw [hG]
  exact (he hz).trans (hAlign z hz)

end Thurston
