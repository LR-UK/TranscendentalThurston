module

public import Thurston.Levy.StableCoverTowerDifferentials
public import Thurston.Levy.StableAlignedCoverLimit
public import Thurston.Levy.StableBaseDifferential

@[expose] public section

/-! # Assembling the finite aligned tower from a retained local branch -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The stabilized atlas and the aligned coefficients on the
selected branch determine the full finite tower. Passing to the
common atlas subsequence keeps the previously retained local mass. -/
theorem exists_common_aligned_finite_cover_limits
    {B : Type*} [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {J : Type*} [Countable J] (j₀ : J)
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    {Y : J → ℕ → Type*} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (H : J → Subgroup (FundamentalGroup B b)) (hH₀ : H j₀ = ⊤)
    (p : (j : J) → (n : ℕ) → Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (A : (j : J) → StableCoverAtlas E (H j) (p j))
    (e : (j : J) → (n : ℕ) → p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : ∀ j, (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)))
    (hA : ∀ j, ∀ᶠ n in atTop, ∃ h : b ∈ (A j).U 0,
      (A j).placedSection n 0 ⟨b, h⟩ = (e j n : Y j n))
    (q : (j : J) → (n : ℕ) → Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    (C : J → ℝ≥0∞) (hC : ∀ j, C j ≠ ⊤) (hNorm : ∀ j n, quadDiffNorm (q j n) ≤ C j)
    (s : (j : J) → (n : ℕ) → ℂ → Y j n) {r : ℝ} (hr : 0 < r)
    (hs : ∀ j, ∀ᶠ n in atTop,
      let D := ball (chartAt ℂ b b) r
      s j n (chartAt ℂ b b) = (e j n : Y j n) ∧ ContinuousOn (s j n) D ∧
        EqOn (p j n ∘ s j n) (E.chart n b) D)
    (L : J → ℂ → ℂ) (c : J → ℝ)
    (hL : ∀ j, TendstoLocallyUniformlyOn (fun n z => pbQD (q j n) (s j n) z z) (L j) atTop
      (ball (chartAt ℂ b b) r))
    (hLhol : DifferentiableOn ℂ (L j₀) (ball (chartAt ℂ b b) r))
    (hLne : ∃ z ∈ ball (chartAt ℂ b b) r, L j₀ z ≠ 0)
    (hc : ∀ j, 0 < c j)
    (hAlign : ∀ j z, z ∈ ball (chartAt ℂ b b) r → L j z = (c j : ℂ) * L j₀ z) :
    ∃ (σ : ℕ → ℕ) (Q : B → ℂ → ℂ)
      (R : (j : J) → SubgroupQuotient b (H j) → ℂ → ℂ),
      StrictMono σ ∧ IsHolQuadDiff Q ∧ Q ≠ 0 ∧ quadDiffNorm Q ≤ C j₀ ∧
      ∀ j, IsHolQuadDiff (R j) ∧ R j ≠ 0 ∧ quadDiffNorm (R j) ≤ C j ∧
        (∀ i, TendstoLocallyUniformlyOn
          (fun n z => pbQD (q j (σ n)) ((A j).chart (σ n) i) z z) (R j ((A j).a i)) atTop
          (chartAt ℂ ((A j).a i) '' (A j).W i)) ∧
        let G := subgroupQuotientProj b (H j)
        (∀ y, ∀ z ∈ pbDom G univ y, R j y z = (c j : ℂ) * pbQD Q G y z) ∧
          ∀ x : B, (G ⁻¹' {x}).Finite := by
  let z₀ := chartAt ℂ b b
  let D := ball z₀ r
  obtain ⟨σ, R, hσ, hR⟩ := exists_common_finite_area_limit_of_stableCoverAtlases H p hp A q hq C hC hNorm
  have hMatch (j : J) : R j ((A j).a 0) =ᶠ[𝓝 z₀] L j := by
    let ρ := min r ((A j).radius 0) / 2
    have hmin : 0 < min r ((A j).radius 0) := lt_min hr ((A j).radius_pos 0)
    have hρ : 0 < ρ := half_pos hmin
    have hHalf : ρ ≤ min r ((A j).radius 0) := by dsimp [ρ]; linarith
    have hρr : ρ ≤ r := hHalf.trans (min_le_left _ _)
    have hρA : ρ ≤ (A j).radius 0 := hHalf.trans (min_le_right _ _)
    have hCD : ball z₀ ρ ⊆ D := ball_subset_ball hρr
    have hS' : ∀ᶠ n in atTop,
        s j n z₀ = (e j n : Y j n) ∧ ContinuousOn (s j n) (ball z₀ ρ) ∧
          EqOn (p j n ∘ s j n) (E.chart n b) (ball z₀ ρ) :=
      (hs j).mono fun _ hn => ⟨hn.1, hn.2.1.mono hCD, hn.2.2.mono hCD⟩
    have hL' : TendstoLocallyUniformlyOn (fun n z => pbQD (q j (σ n)) (s j (σ n)) z z) (L j) atTop
        (ball z₀ ρ) := by
      intro u hu z hz
      obtain ⟨V, hV, hUni⟩ := (hL j).mono hCD u hu z hz
      exact ⟨V, hV, hσ.tendsto_atTop.eventually hUni⟩
    have h := (A j).eqOn_limit_of_selected_sheet (hp j) (e j) (ha j) (hA j) (s j) hρ hρA hS'
      (q j) σ hσ (R j ((A j).a 0)) (L j) ((hR j).2.2 0) hL'
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with z hz
    exact h hz
  have hQexist (K : Subgroup (FundamentalGroup B b)) (hK : K = ⊤)
      (R : SubgroupQuotient b K → ℂ → ℂ) (hR : IsHolQuadDiff R) :
      ∃ Q : B → ℂ → ℂ, IsHolQuadDiff Q ∧ quadDiffNorm Q ≤ quadDiffNorm R ∧
        Q b =ᶠ[𝓝 z₀] R (SubgroupQuotient.basepointFiber b K) := by
    subst K
    exact exists_base_quadDiff_of_trivial_limiting_cover b hR
  obtain ⟨Q, hQ, hQNorm, hQNear⟩ := hQexist (H j₀) hH₀ (R j₀) (hR j₀).1
  have hNear : Q b =ᶠ[𝓝 z₀] L j₀ := by
    have h := hMatch j₀
    rw [ha j₀] at h
    exact hQNear.trans h
  have hNoZero : ¬ L j₀ =ᶠ[𝓝 z₀] (fun _ => 0) := by
    intro he
    have h := (hLhol.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball z₀ r).isPreconnected (mem_ball_self hr) he
    obtain ⟨z, hz, hn⟩ := hLne
    exact hn (h hz)
  have hQn : Q ≠ 0 := by
    intro he
    apply hNoZero
    filter_upwards [hNear] with z hz
    exact hz.symm.trans (by rw [he]; rfl)
  have hRne (j : J) : R j ≠ 0 := by
    intro he
    apply hNoZero
    filter_upwards [hMatch j, isOpen_ball.mem_nhds (mem_ball_self hr)] with z h hz
    have hh : (c j : ℂ) * L j₀ z = 0 := by
      rw [← hAlign j z hz, ← h, he, Pi.zero_apply, Pi.zero_apply]
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (hc j).ne')
  refine ⟨σ, Q, R, hσ, hQ, hQn, hQNorm.trans (hR j₀).2.1, fun j => ?_⟩
  refine ⟨(hR j).1, hRne j, (hR j).2.1, (hR j).2.2, ?_⟩
  let G := subgroupQuotientProj b (H j)
  have hG : G ((A j).a 0) = b := (congrArg G (ha j)).trans (SubgroupQuotient.basepointFiber b (H j)).2
  have hCentre : chartAt ℂ ((A j).a 0) ((A j).a 0) = z₀ := by
    rw [chartAt_limitingCover_apply]
    change chartAt ℂ (G ((A j).a 0)) (G ((A j).a 0)) = _
    rw [hG]
  apply finite_limitingCover_of_aligned_preferred_coefficients hQ hQn (hR j).1
    (((hR j).2.1.trans_lt (hC j).lt_top).ne) ((A j).a 0) (hc j)
  rw [hCentre]
  filter_upwards [hMatch j, hNear, isOpen_ball.mem_nhds (mem_ball_self hr)] with z h h₀ hz
  change R j ((A j).a 0) z = (c j : ℂ) * Q (G ((A j).a 0)) z
  rw [hG, h, h₀]
  exact hAlign j z hz

end Thurston
