module

public import Thurston.Levy.StableCompactBufferedDiscs
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # One finite buffered chart cover over all the stable compact parts -/

open Set Filter Function Metric Topology MeasureTheory
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The compact regions in a stable limit are covered by finitely
many common normalized chart discs on the actual surfaces. The
index specifies the stable component and the chosen chart centre. -/
theorem exists_finite_buffered_disc_cover_of_stable_components
    {J : Type*} [Finite J] {B : J → Type*}
    [∀ j, TopologicalSpace (B j)] [∀ j, ChartedSpace ℂ (B j)]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (b : (j : J) → B j) (E : (j : J) → StableConformalPlacements (X := X) (b j))
    (K : (j : J) → Set (B j)) (hK : ∀ j, IsCompact (K j))
    (C : (n : ℕ) → Set (X n))
    (hCover : ∀ᶠ n in atTop, C n ⊆ ⋃ j,
      (E j).place n '' ((Subtype.val : (E j).core n → B j) ⁻¹' K j)) :
    ∃ s : (j : J) → Finset (K j),
      let I := (j : J) × ↥(s j)
      let a (i : I) : B i.1 := i.2
      let c (i : I) := chartAt ℂ (a i) (a i)
      let R (i : I) := (E i.1).radius (a i)
      let e (n : ℕ) (i : I) := (E i.1).chart n (a i)
      ∀ᶠ n in atTop,
        C n ⊆ ⋃ i : I, e n i '' ball (c i) (3 * R i / 4) ∧
        ∀ i : I,
          (∀ z ∈ ball (c i) (R i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n i) z) ∧
          InjOn (e n i) (ball (c i) (R i)) ∧
          MeasurableSet (e n i '' ball (c i) (3 * R i / 4)) := by
  classical
  choose s hs using fun j => (E j).exists_finite_buffered_disc_cover (hK j)
  refine ⟨s, ?_⟩
  let I := (j : J) × ↥(s j)
  let a (i : I) : B i.1 := i.2
  let c (i : I) := chartAt ℂ (a i) (a i)
  let R (i : I) := (E i.1).radius (a i)
  let e (n : ℕ) (i : I) := (E i.1).chart n (a i)
  filter_upwards [hCover, Filter.eventually_all.2 hs] with n hCov hAll
  choose hIn hC hProps using hAll
  have hRad (i : I) : 0 < R i := (E i.1).radius_pos (a i)
  refine ⟨?_, fun i => ?_⟩
  · intro x hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 (hCov hx)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hC j ⟨y, hy⟩)
    let i' : I := ⟨j, i⟩
    have hSub : closedBall (c i') (R i' / 2) ⊆ ball (c i') (3 * R i' / 4) :=
      closedBall_subset_ball (by linarith [hRad i'])
    exact mem_iUnion.2 ⟨i', image_mono hSub hi⟩
  · obtain ⟨hHol, hInj, -⟩ := hProps i.1 i.2
    refine ⟨hHol, hInj, ?_⟩
    let U := ball (c i) (R i)
    let V := ball (c i) (3 * R i / 4)
    have hVU : V ⊆ U := ball_subset_ball (by linarith [hRad i])
    have hOpen : IsOpen (e n i '' V) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      have hV : IsOpen V := isOpen_ball
      have hD : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n i) w := by
        filter_upwards [hV.mem_nhds hz] with w hw
        exact hHol w (hVU hw)
      obtain ⟨s, hs, he, he'⟩ := MS.exists_holomorphic_localInverse hD
        ⟨V, hV.mem_nhds hz, hInj.mono hVU⟩
      have hsz : s (e n i z) = z := he.self_of_nhds
      have hsz' : s (e n i z) ∈ V := hsz.symm ▸ hz
      filter_upwards [he', hs.self_of_nhds.continuousAt.eventually (hV.mem_nhds hsz')]
        with w hw hsw
      exact ⟨s w, hsw, hw⟩
    exact hOpen.measurableSet

end Thurston
