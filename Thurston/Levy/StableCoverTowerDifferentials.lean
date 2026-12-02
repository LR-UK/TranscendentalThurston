module

public import Thurston.Levy.CommonGlobalStableLimits
public import Thurston.Levy.StableCoverAtlasArea
public import Thurston.Levy.StableCoverAtlasOverlap

@[expose] public section

/-! # The common finite-area limit on the actual stabilized covering tower -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
  {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
  {b : B} {H : Subgroup (FundamentalGroup B b)}
  {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}

/-- The area of a compact subset of one placed chart is bounded by
the whole differential's area on every sufficiently late surface. -/
theorem StableCoverAtlas.eventually_compact_area_le (A : StableCoverAtlas E H p)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (i : ℕ) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ chartAt ℂ (A.a i) '' A.W i) :
    ∀ᶠ n in atTop, (∫⁻ z in K, ‖pbQD (q n) (A.chart n i) z z‖ₑ) ≤ quadDiffNorm (q n) := by
  let U := chartAt ℂ (A.a i) '' A.W i
  have hU : IsOpen U := (chartAt ℂ (A.a i)).isOpen_image_of_subset_source (A.openW i) (A.chartW i)
  filter_upwards [A.placed_chart i] with n hn
  obtain ⟨-, -, hInj⟩ := hn
  have hInjU : InjOn (A.chart n i) U := by
    change InjOn (A.chart n i) (chartAt ℂ (A.a i) '' A.W i)
    rwa [A.round i]
  have h := tsum_lintegral_pbQD_le_quadDiffNorm_on (ι := Unit) (hq n) (fun _ => A.chart n i)
    (U := fun _ => U) (W := fun _ => K) (fun _ => hU)
    (fun _ => hK.isClosed.measurableSet) (fun _ => hKU)
    (fun _ z hz => A.holomorphic n i z hz) (fun _ => hInjU)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  rw [tsum_fintype] at h
  simpa [Finset.univ_unique] using h

/-- The countably many placed atlases on the stabilized tower admit
a single subsequence of holomorphic quadratic differential limits.
Each global limit has the same total area bound as its moving
differentials. -/
theorem exists_common_finite_area_limit_of_stableCoverAtlases
    [IsManifold 𝓘(ℂ) ω B]
    {J : Type*} [Countable J] (H : J → Subgroup (FundamentalGroup B b))
    {Y : J → ℕ → Type*} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    (p : (j : J) → (n : ℕ) → Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (A : (j : J) → StableCoverAtlas E (H j) (p j))
    (q : (j : J) → (n : ℕ) → Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    (C : J → ℝ≥0∞) (hC : ∀ j, C j ≠ ⊤) (hNorm : ∀ j n, quadDiffNorm (q j n) ≤ C j) :
    ∃ (σ : ℕ → ℕ) (Q : (j : J) → SubgroupQuotient b (H j) → ℂ → ℂ), StrictMono σ ∧
      ∀ j, IsHolQuadDiff (Q j) ∧ quadDiffNorm (Q j) ≤ C j ∧
        ∀ i, TendstoLocallyUniformlyOn
          (fun n z => pbQD (q j (σ n)) ((A j).chart (σ n) i) z z) (Q j ((A j).a i)) atTop
          (chartAt ℂ ((A j).a i) '' (A j).W i) := by
  let F (n : ℕ) (j : J) (i : ℕ) (z : ℂ) := pbQD (q j n) ((A j).chart n i) z z
  have hD (j : J) (i : ℕ) : IsOpen (chartAt ℂ ((A j).a i) '' (A j).W i) :=
    (chartAt ℂ ((A j).a i)).isOpen_image_of_subset_source ((A j).openW i) ((A j).chartW i)
  have hF (n : ℕ) (j : J) (i : ℕ) : DifferentiableOn ℂ (F n j i) (chartAt ℂ ((A j).a i) '' (A j).W i) :=
    differentiableOn_pbQD_diagonal (hq j n) (hD j i) ((A j).holomorphic n i)
  apply exists_common_global_stable_quadDiffs (fun j => (A j).a) (fun j => (A j).W) (fun j => (A j).P)
    (fun j => (A j).openW) (fun j => (A j).chartW) (fun j => (A j).partition) (fun j => (A j).partition_sub)
    F C hC (fun n j i => (hF n j i).continuousOn) (fun j i => Eventually.of_forall fun n => hF n j i)
  · intro j i K hK hU
    filter_upwards [(A j).eventually_compact_area_le (q j) (hq j) i K hK hU] with n hn
    exact ⟨(hF n j i).mono hU, hn.trans (hNorm j n)⟩
  · intro j s K hK hKP
    filter_upwards [(A j).eventually_sum_compact_area_le (hp j) (q j) (hq j) s K hK hKP] with n hn
    exact hn.trans (hNorm j n)
  · exact fun j => (A j).exists_coefficient_change (hp j) (q j) (hq j)

end Thurston
