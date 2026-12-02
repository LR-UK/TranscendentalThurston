module

public import Thurston.Levy.StableCoverAtlas
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Finitely many atlas patches along a buffered compact cap curve -/

open Set Function Metric Topology TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A compact parametrized cap curve admits a finite cover by
buffered discs, each projecting into a smaller reference disc of
the chosen cover atlas. -/
theorem StableCoverAtlas.exists_finite_cap_patches
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {P : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas P H p)
    {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : ℂ → SubgroupQuotient b H) (hf : ContinuousOn f U) :
    ∃ s : Finset K, ∃ (i : s → ℕ) (δ r R : s → ℝ),
      K ⊆ ⋃ x : s, ball ((x : K) : ℂ) (δ x) ∧
      ∀ x : s, 0 < δ x ∧ 0 ≤ r x ∧ r x < R x ∧ R x < A.radius (i x) ∧
        closedBall ((x : K) : ℂ) (δ x) ⊆ U ∧
        MapsTo f (closedBall ((x : K) : ℂ) (δ x)) (A.W (i x)) ∧
        MapsTo (chartAt ℂ (A.a (i x)) ∘ f) (closedBall ((x : K) : ℂ) (δ x))
          (closedBall (chartAt ℂ (A.a (i x)) (A.a (i x))) (r x)) := by
  classical
  let c (j : ℕ) := chartAt ℂ (A.a j) (A.a j)
  have hLocal (x : K) : ∃ (i : ℕ) (δ r R : ℝ), 0 < δ ∧ 0 ≤ r ∧ r < R ∧ R < A.radius i ∧
      closedBall (x : ℂ) δ ⊆ U ∧ MapsTo f (closedBall (x : ℂ) δ) (A.W i) ∧
      MapsTo (chartAt ℂ (A.a i) ∘ f) (closedBall (x : ℂ) δ) (closedBall (c i) r) := by
    have hP : f x ∈ ⋃ i, A.P i := A.partition.2.2.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.1 hP
    have hWi := A.partition_sub i hi
    have hBound : dist (chartAt ℂ (A.a i) (f x)) (c i) < A.radius i := by
      have h := mem_image_of_mem (chartAt ℂ (A.a i)) hWi
      rw [A.round i, mem_ball] at h
      simpa only [c, chartAt_limitingCover_apply] using h
    let a := dist (chartAt ℂ (A.a i) (f x)) (c i)
    let r := (a + A.radius i) / 2
    let R := (r + A.radius i) / 2
    have hr : 0 ≤ r := by dsimp [r, a]; linarith [dist_nonneg (x := chartAt ℂ (A.a i) (f x)) (y := c i)]
    have har : a < r := by dsimp [r, a]; linarith
    have hradius : r < A.radius i := by dsimp [r, a]; linarith
    have hCf := hf.continuousAt (hU.mem_nhds (hKU x.2))
    have hChart := (chartAt ℂ (A.a i)).continuousOn.continuousAt
      ((chartAt ℂ (A.a i)).open_source.mem_nhds (A.chartW i hWi))
    have hC := hChart.comp hCf
    have hN : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ U ∧ f z ∈ A.W i ∧
        chartAt ℂ (A.a i) (f z) ∈ ball (c i) r := by
      filter_upwards [hU.mem_nhds (hKU x.2), hCf.eventually ((A.openW i).mem_nhds hWi),
        hC.eventually (isOpen_ball.mem_nhds (mem_ball.2 har))] with z hz hw hB
      exact ⟨hz, hw, hB⟩
    obtain ⟨η, hη, hE⟩ := Metric.eventually_nhds_iff_ball.1 hN
    have hSub := closedBall_subset_ball (x := (x : ℂ)) (half_lt_self hη)
    refine ⟨i, η / 2, r, R, half_pos hη, hr, by dsimp [R]; linarith,
      by dsimp [R]; linarith, ?_, ?_, ?_⟩
    · exact fun _ hz => (hE _ (hSub hz)).1
    · exact fun z hz => (hE z (hSub hz)).2.1
    · exact fun z hz => ball_subset_closedBall (hE z (hSub hz)).2.2
  choose i δ r R hδ hr hrR hRA hU' hfW hfsmall using hLocal
  have hc : K ⊆ ⋃ x : K, ball (x : ℂ) (δ x) :=
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : ℂ) (δ x))
    (fun _ => isOpen_ball) hc
  refine ⟨s, fun x => i x, fun x => δ x, fun x => r x, fun x => R x, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hz'⟩
  · exact fun x => ⟨hδ x, hr x, hrR x, hRA x, hU' x, hfW x, hfsmall x⟩

end Thurston

