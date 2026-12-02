module

public import Thurston.Levy.StableChartCoversReference
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

/-! # Finite buffered conformal charts on placed compact parts -/

open Set Filter Function Metric Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A compact part in the smooth limit is covered, in the moving
surfaces, by finitely many smaller conformal discs with a common
choice of larger buffer for each disc. Their images are measurable
on every sufficiently late surface. -/
theorem StableConformalPlacements.exists_finite_buffered_disc_cover
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    {K : Set B} (hK : IsCompact K) :
    ∃ s : Finset K, ∀ᶠ n in atTop, ∃ h : K ⊆ E.core n,
      (∀ y : K, E.place n ⟨y, h y.2⟩ ∈
        ⋃ a : s, E.chart n a '' closedBall (chartAt ℂ (a : B) a) (E.radius a / 2)) ∧
      ∀ a : s,
        let c := chartAt ℂ (a : B) a
        (∀ z ∈ ball c (E.radius a), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart n a) z) ∧
        InjOn (E.chart n a) (ball c (E.radius a)) ∧
        MeasurableSet (E.chart n a '' closedBall c (E.radius a / 2)) := by
  classical
  let c (a : K) := chartAt ℂ (a : B) a
  let V (a : K) := (chartAt ℂ (a : B)).symm '' ball (c a) (E.radius a / 4)
  have hVt (a : K) : ball (c a) (E.radius a / 4) ⊆ (chartAt ℂ (a : B)).target := by
    have hh := E.radius_pos a
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (E.radius_chart a)
  have hVo (a : K) : IsOpen (V a) :=
    (chartAt ℂ (a : B)).isOpen_image_symm_of_subset_target isOpen_ball (hVt a)
  have hVa (a : K) : (a : B) ∈ V a :=
    ⟨c a, mem_ball_self (by linarith [E.radius_pos a]),
      (chartAt ℂ (a : B)).left_inv (mem_chart_source ℂ (a : B))⟩
  have hCov : K ⊆ ⋃ a, V a := fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, hVa ⟨a, ha⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hCov
  have hEach (a : s) := E.eventually_chart_covers_reference_disc (a : B)
    (show 0 ≤ E.radius a / 4 by linarith [E.radius_pos a])
    (show E.radius a / 4 < E.radius a / 2 by linarith [E.radius_pos a])
    (show E.radius a / 2 < E.radius a by linarith [E.radius_pos a])
  refine ⟨s, ?_⟩
  filter_upwards [E.exhausts K hK, Filter.eventually_all.2 hEach,
    Filter.eventually_all.2 (fun a : s => E.holomorphic a),
    Filter.eventually_all.2 (fun a : s => E.chart_injective a)] with n hn hCore hHol hInj
  refine ⟨hn, ?_, fun a => ⟨hHol a, hInj a, ?_⟩⟩
  · intro y
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 (hs y.2)
    obtain ⟨z, hz, he⟩ := hy
    let a' : s := ⟨a, ha⟩
    obtain ⟨h, hPlace⟩ := hCore a'
    have h' := hPlace z (ball_subset_closedBall hz)
    apply mem_iUnion.2
    refine ⟨a', ?_⟩
    have heq : (⟨(chartAt ℂ (a : B)).symm z, h (ball_subset_closedBall hz)⟩ : E.core n) =
        ⟨(y : B), hn y.2⟩ := Subtype.ext he
    exact congrArg (E.place n) heq ▸ h'
  · let M := closedBall (c a) (E.radius a / 2)
    have hM : M ⊆ ball (c a) (E.radius a) :=
      closedBall_subset_ball (by linarith [E.radius_pos a])
    have hc : ContinuousOn (E.chart n (a : B)) M :=
      fun z hz => ((hHol a z (hM hz)).continuousAt.continuousWithinAt)
    exact ((isCompact_closedBall (c a) (E.radius a / 2)).image_of_continuousOn hc).isClosed.measurableSet

end Thurston
