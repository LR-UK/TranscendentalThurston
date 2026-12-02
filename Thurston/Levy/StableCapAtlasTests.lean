module

public import Thurston.Levy.StableCapAtlasPatches

@[expose] public section

/-! # Compact sheet tests for all cap collars of a cut core -/

open Set Function Metric Topology TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Choose the finite sheet tests needed to evaluate all cap circles.
The tests lie in the larger cut, and each is contained in one reference
atlas chart with a buffer in its coordinates. -/
theorem StableCoverAtlas.exists_compact_tests_for_cap_collars
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {P : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas P H p)
    {I : Type*} [Finite I] (K : Set (SubgroupQuotient b H))
    (U C : I → Set ℂ) (hU : ∀ i, IsOpen (U i)) (hC : ∀ i, IsCompact (C i))
    (hCU : ∀ i, C i ⊆ U i)
    (f : I → ℂ → SubgroupQuotient b H) (hf : ∀ i, ContinuousOn (f i) (U i))
    (hK : ∀ i, MapsTo (f i) (U i) K) :
    ∃ s : (i : I) → Finset (C i), let J := (i : I) × ↥(s i)
      ∃ (k : J → ℕ) (δ r R : J → ℝ) (D : J → Set K),
        let V (j : J) := ball (((j.2 : C j.1) : ℂ)) (δ j)
        (∀ i, C i ⊆ ⋃ x : s i, V ⟨i, x⟩) ∧
        (∀ j, IsCompact (D j) ∧ ∀ x : K, x ∈ D j → (x : SubgroupQuotient b H) ∈ A.W (k j)) ∧
        ∀ j, 0 ≤ r j ∧ r j < R j ∧ R j < A.radius (k j) ∧ V j ⊆ U j.1 ∧
          MapsTo (f j.1) (V j) (A.W (k j)) ∧
          MapsTo (chartAt ℂ (A.a (k j)) ∘ f j.1) (V j)
            (closedBall (chartAt ℂ (A.a (k j)) (A.a (k j))) (r j)) ∧
          ∀ z (hz : z ∈ V j), ∃ h : f j.1 z ∈ K, (⟨f j.1 z, h⟩ : K) ∈ D j := by
  classical
  choose s k' δ' r' R' hCover hPatch using
    fun i => A.exists_finite_cap_patches (hU i) (hC i) (hCU i) (f i) (hf i)
  let J := (i : I) × ↥(s i)
  let k (j : J) := k' j.1 j.2
  let δ (j : J) := δ' j.1 j.2
  let r (j : J) := r' j.1 j.2
  let R (j : J) := R' j.1 j.2
  let V (j : J) := ball (((j.2 : C j.1) : ℂ)) (δ j)
  let W (j : J) := closedBall (((j.2 : C j.1) : ℂ)) (δ j)
  have hWU (j : J) : W j ⊆ U j.1 := (hPatch j.1 j.2).2.2.2.2.1
  let F (j : J) (y : W j) : K := ⟨f j.1 y, hK j.1 (hWU j y.2)⟩
  let D (j : J) : Set K := range (F j)
  refine ⟨s, k, δ, r, R, D, hCover, ?_, ?_⟩
  · intro j
    have : CompactSpace (W j) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hF : Continuous (F j) :=
      (continuousOn_iff_continuous_domRestrict.1 ((hf j.1).mono (hWU j))).subtype_mk _
    refine ⟨isCompact_range hF, ?_⟩
    rintro x ⟨y, rfl⟩
    exact (hPatch j.1 j.2).2.2.2.2.2.1 y.2
  · intro j
    obtain ⟨_, hr, hrR, hR, hU', hMap, hSmall⟩ := hPatch j.1 j.2
    refine ⟨hr, hrR, hR, ball_subset_closedBall.trans hU', hMap.mono ball_subset_closedBall subset_rfl,
      hSmall.mono ball_subset_closedBall subset_rfl, fun z hz => ?_⟩
    exact ⟨hK j.1 (hWU j (ball_subset_closedBall hz)), mem_range_self (⟨z, ball_subset_closedBall hz⟩ : W j)⟩

end Thurston

