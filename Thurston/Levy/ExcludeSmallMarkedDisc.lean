module

public import Thurston.Levy.GenusOfPlanarCore
public import Thurston.Levy.CollaredCoreInChart
public import Thurston.Levy.SmallMarkedDiscChart
public import Thurston.Levy.ComplementaryDiscPoles

@[expose] public section

/-! # The cap winding identity excludes a core inside a disc with at most one mark -/

open Set Function Metric Topology Filter TauCeti LiZhongQC
open scoped Classical
noncomputable section

namespace Thurston

/-- The placed core of a filled surface cannot lie inside a disc
with at most one mark. The geometric inputs are that the placement
matches the boundary circles and that the cap turning formula holds
on each complementary disc. -/
theorem not_subset_small_marked_disc_of_cap_turning
    {I X Y : Type*} [Fintype I] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {L : Set Y} (F : ClosedDiscFilling I Y L) (E : L ≃ₜ K)
    (C : I → Set X) (hMatch : ∀ j (x : L), (x : Y) ∈ F.boundary j ↔ (E x : X) ∈ C j)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hConn : IsPreconnected (interior K)) (hcl : K ⊆ closure (interior K))
    (hJ : ∀ j, IsJordanCurve (C j)) (hFront : frontier K = ⋃ j, C j)
    (hSep : Pairwise fun j k => Disjoint (C j) (C k))
    (hSide : ∀ x ∈ frontier K, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ K))
    (A : Finset X) (D : Divisor X) (m : I → ℤ) (hPole : ∀ x, D x < 0 → x ∈ A)
    (hFour : HasGenus Y 0 → 4 ≤ (Finset.univ.filter fun j => m j = -1).card)
    (hTurn : ∀ (j : I) (d : ℂ → X), ContinuousOn d (closedBall 0 1) → InjOn d (closedBall 0 1) →
      IsOpen (d '' ball 0 1) → Disjoint (d '' ball 0 1) K → d '' sphere 0 1 = C j →
      m j + 2 = 2 + ∑ x ∈ D.support.filter (fun x => x ∈ d '' ball 0 1), D x)
    (f : ℂ → X) (hf : IsLocalHomeomorph f) (hfi : InjOn f (closedBall 0 1))
    (marks : Finset X) (hmarks : marks.card ≤ 1)
    (hMark : f '' closedBall (0 : ℂ) 1 ∩ (A : Set X) ⊆ (marks : Set X)) :
    ¬ K ⊆ f '' closedBall (0 : ℂ) 1 := by
  classical
  intro hSmall
  obtain ⟨r, e, hr, hSource, hTarget, he, hTargetMarks⟩ :=
    exists_ambient_chart_enlarging_marked_disc A.finite_toSet hf hfi
  have hKT : K ⊆ e.target := by
    rw [hTarget]
    exact hSmall.trans (image_mono (closedBall_subset_ball hr))
  let U := e.symm '' K
  let B (j : I) := e.symm '' C j
  have hPlanar := planar_collared_core_of_ambient_chart C e hK hne hKT hConn hcl hJ hFront hSep hSide
  let k := compactChartHomeomorph hK (e.symm.continuousOn.mono hKT) (e.symm.injOn.mono hKT)
  let J : L ≃ₜ U := E.trans k
  have hCt (j : I) : C j ⊆ e.target := by
    have hj : C j ⊆ frontier K := by rw [hFront]; exact subset_iUnion C j
    exact hj.trans (hK.isClosed.frontier_subset.trans hKT)
  have hJmatch (j : I) (x : L) : (x : Y) ∈ F.boundary j ↔ (J x : ℂ) ∈ B j := by
    rw [hMatch j x]
    change (E x : X) ∈ C j ↔ e.symm (E x) ∈ e.symm '' C j
    constructor
    · exact mem_image_of_mem _
    · rintro ⟨z, hz, heq⟩
      exact e.symm.injOn (hCt j hz) (hKT (E x).2) heq ▸ hz
  have hgen := hasGenus_zero_of_planar_bordered_core F J B hJmatch hPlanar.compact
    hPlanar.interior_nonempty hPlanar.connected_interior hPlanar.dense_interior hPlanar.jordan
    hPlanar.frontier_eq hPlanar.disjoint_boundary hPlanar.exterior
  have hUball : U ⊆ ball (0 : ℂ) r := by
    rintro z ⟨x, hx, rfl⟩
    rw [← hSource]
    exact e.map_target (hKT hx)
  obtain ⟨outer, -, -, hOut, hBall, hDisj⟩ := planar_core_outer_boundary_and_inner_caps B
    hPlanar.compact.isClosed (hPlanar.interior_nonempty.mono interior_subset)
    hPlanar.connected_interior hPlanar.dense_interior hPlanar.jordan hPlanar.frontier_eq
    hPlanar.disjoint_boundary hPlanar.exterior (zero_lt_one.trans hr) hUball
  choose s hS hO hC using fun j => (hPlanar.jordan j).exists_homeomorph_image_sphere
  let d (j : I) : ℂ → X := e ∘ s j
  have hImg (j : I) (V : Set ℂ) : d j '' V = e '' (s j '' V) := by
    change (fun z => e (s j z)) '' V = _
    exact (Set.image_image e (s j : ℂ → ℂ) V).symm
  have hCsrc (j : I) : filledHull (B j) ⊆ e.source := hSource.symm ▸ hBall j
  have hMap (j : I) : MapsTo (s j) (closedBall (0 : ℂ) 1) e.source :=
    fun z hz => hCsrc j (hC j ▸ mem_image_of_mem _ hz)
  have hdc (j : I) : ContinuousOn (d j) (closedBall (0 : ℂ) 1) :=
    e.continuousOn.comp (s j).continuous.continuousOn (hMap j)
  have hdi (j : I) : InjOn (d j) (closedBall (0 : ℂ) 1) :=
    fun x hx y hy heq => (s j).injective (e.injOn (hMap j hx) (hMap j hy) heq)
  have hdopen (j : I) : IsOpen (d j '' ball (0 : ℂ) 1) := by
    rw [hImg]
    exact e.isOpen_image_of_subset_source ((s j).isOpenMap _ isOpen_ball)
      (by
        intro x hx
        obtain ⟨z, hz, heq⟩ := hx
        exact heq ▸ hMap j (ball_subset_closedBall hz))
  have hdCircle (j : I) : d j '' sphere (0 : ℂ) 1 = C j := by
    rw [hImg, hS]
    change e '' (e.symm '' C j) = C j
    rw [Set.image_image]
    exact Set.image_congr (fun z hz => e.right_inv (hCt j hz)) |>.trans (image_id _)
  have hdOut (j : I) (hj : j ≠ outer) : Disjoint (d j '' ball (0 : ℂ) 1) K := by
    rw [hImg, hO]
    apply Set.disjoint_left.2
    rintro _ ⟨z, hz, rfl⟩ hzK
    exact Set.disjoint_left.1 (hOut j hj) hz ⟨e z, hzK, e.left_inv (hCsrc j hz.1)⟩
  have hdTarget (j : I) : d j '' ball (0 : ℂ) 1 ⊆ e.target := by
    rw [hImg, hO]
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hCsrc j hz.1)
  have hdDisj (j k : I) (hj : j ≠ outer) (hk : k ≠ outer) (hjk : j ≠ k) :
      Disjoint (d j '' ball (0 : ℂ) 1) (d k '' ball (0 : ℂ) 1) := by
    rw [hImg, hO, hImg, hO]
    apply Set.disjoint_left.2
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have h := e.injOn (hCsrc k hw.1) (hCsrc j hz.1) heq
    exact Set.disjoint_left.1 (hDisj j k hj hk hjk) hz.1 (h ▸ hw.1)
  let P := Finset.univ.filter fun j => m j = -1
  let points (j : I) := D.support.filter fun x => x ∈ d j '' ball (0 : ℂ) 1
  refine false_of_four_simple_caps_in_one_marked_disc P {outer} marks points D
    (hFour hgen) (by simp) hmarks ?_ ?_ ?_
  · intro j hj hj₀ x hx hneg
    have hxV := (Finset.mem_filter.1 hx).2
    exact hMark ⟨hTargetMarks ⟨hdTarget j hxV, hPole x hneg⟩, hPole x hneg⟩
  · intro j hj hj₀
    have hj' : j ≠ outer := fun h => hj₀ (Finset.mem_singleton.2 h)
    have hm : m j = -1 := (Finset.mem_filter.1 hj).2
    simpa [hm, points] using hTurn j (d j) (hdc j) (hdi j) (hdopen j) (hdOut j hj') (hdCircle j)
  · intro j hj hj₀ k hk hk₀ hjk
    have hd := hdDisj j k (fun h => hj₀ (Finset.mem_singleton.2 h))
      (fun h => hk₀ (Finset.mem_singleton.2 h)) hjk
    exact Finset.disjoint_left.2 fun x hx hy =>
      Set.disjoint_left.1 hd (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2

end Thurston
