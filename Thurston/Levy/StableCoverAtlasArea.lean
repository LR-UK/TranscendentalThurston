module

public import Thurston.Levy.StableCoverAtlas
public import Thurston.Levy.StableDisjointChartPieces
public import Thurston.Analysis.MeasurableBranchArea

@[expose] public section

/-! # Simultaneous area bounds for the charts of the limiting covering -/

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

/-- The reference sheet above the coordinate of a partition piece
lies in that same piece. -/
theorem StableCoverAtlas.reference_at_partition_coordinate (A : StableCoverAtlas E H p)
    (i : ℕ) {z : ℂ} (hz : z ∈ chartAt ℂ (A.a i) '' A.P i) :
    let d := subgroupQuotientProj b H (A.a i)
    let x := (chartAt ℂ d).symm z
    ∃ hx : x ∈ A.U i, A.reference i ⟨x, hx⟩ ∈ A.P i := by
  intro d x
  obtain ⟨y, hy, he⟩ := hz
  have hys := A.chartW i (A.partition_sub i hy)
  have hz' : z ∈ (chartAt ℂ (A.a i)).target := he ▸ (chartAt ℂ (A.a i)).map_source hys
  have hy' : (chartAt ℂ (A.a i)).symm z = y := he ▸ (chartAt ℂ (A.a i)).left_inv hys
  have hproj := chartAt_limitingCover_symm_project (A.a i) hz'
  rw [hy'] at hproj
  obtain ⟨h, hs⟩ := A.reference_section i y (A.partition_sub i hy)
  change subgroupQuotientProj b H y = x at hproj
  have hx : x ∈ A.U i := hproj ▸ h
  have he : A.reference i ⟨x, hx⟩ = y :=
    (congrArg (A.reference i) (Subtype.ext hproj.symm)).trans hs
  exact ⟨hx, he.symm ▸ hy⟩

/-- Finite sets of disjoint partition pieces have disjoint moving
images on all sufficiently late surfaces. -/
theorem StableCoverAtlas.eventually_disjoint_partition_pieces (A : StableCoverAtlas E H p)
    (hp : ∀ n, IsCoveringMap (p n)) (s : Finset ℕ) (K : ℕ → Set ℂ)
    (hK : ∀ i, IsCompact (K i)) (hSub : ∀ i, K i ⊆ chartAt ℂ (A.a i) '' A.P i) :
    ∀ᶠ n in atTop, Pairwise (Disjoint on fun i : s => A.chart n i '' K i) := by
  classical
  let G := subgroupQuotientProj b H
  let d (i : ℕ) := G (A.a i)
  let D (i : ℕ) := ball (chartAt ℂ (d i) (d i)) (A.radius i)
  have hD (i : ℕ) : K i ⊆ D i :=
    (hSub i |>.trans (image_mono (A.partition_sub i))).trans (A.round i).subset
  have hD' (i : ℕ) : K i ⊆ ball (chartAt ℂ (d i) (d i)) (E.radius (d i)) :=
    (hD i).trans (ball_subset_ball (A.radius_small i).le)
  have hImg (i : ℕ) : (chartAt ℂ (d i)).symm '' K i ⊆ A.U i := by
    rintro _ ⟨z, hz, rfl⟩
    exact (A.reference_at_partition_coordinate i (hSub i hz)).choose
  have hChart (i : ℕ) : ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n (d i)) (K i) (A.U i),
      ∀ z (hz : z ∈ K i), A.chart n i z = A.placedSection n i ⟨E.coordinate n (d i) z, h hz⟩ := by
    filter_upwards [A.placed_chart i] with n hn
    obtain ⟨h, hEq, -⟩ := hn
    exact ⟨h.mono (hD i) subset_rfl, fun z hz => (hEq z (hD i hz)).1⟩
  have hPair (i j : s) (hij : i ≠ j) : ∀ᶠ n in atTop, Disjoint (A.chart n i '' K i) (A.chart n j '' K j) := by
    have hPlace : ∀ᶠ n in atTop, ∃ (hu : A.U i ⊆ E.core n) (hv : A.U j ⊆ E.core n),
        (∀ z : A.U i, p n (A.placedSection n i z) = E.place n ⟨z, hu z.2⟩) ∧
        (∀ z : A.U j, p n (A.placedSection n j z) = E.place n ⟨z, hv z.2⟩) := by
      filter_upwards [A.placed_projection i, A.placed_projection j] with n ⟨hu, hs⟩ ⟨hv, ht⟩
      exact ⟨hu, hv, hs, ht⟩
    apply E.eventually_disjoint_placed_sheet_images p hp (d i) (d j)
      (hK i) (hK j) (hD' i) (hD' j) (A.openU i) (A.openU j) (hImg i) (hImg j)
      (fun n => A.placedSection n i) (fun n => A.placedSection n j) hPlace
      ?_ (fun n => A.chart n i) (fun n => A.chart n j) (hChart i) (hChart j)
    intro x hx hy
    have hNe : A.reference i ⟨x, hImg i hx⟩ ≠ A.reference j ⟨x, hImg j hy⟩ := by
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, hEq⟩ := hy
      obtain ⟨_, hui⟩ := A.reference_at_partition_coordinate i (hSub i hu)
      obtain ⟨hvjMem, hvj⟩ := A.reference_at_partition_coordinate j (hSub j hv)
      have hvj' : A.reference j ⟨(chartAt ℂ (d i)).symm u, hImg j ⟨v, hv, hEq⟩⟩ ∈ A.P j := by
        have h : (⟨(chartAt ℂ (d j)).symm v, hvjMem⟩ : A.U j) =
            ⟨(chartAt ℂ (d i)).symm u, hImg j ⟨v, hv, hEq⟩⟩ := Subtype.ext hEq
        exact (congrArg (A.reference j) h) ▸ hvj
      intro h
      exact Set.disjoint_left.1 (A.partition.2.1 (Subtype.val_injective.ne hij)) hui (h.symm ▸ hvj')
    filter_upwards [A.overlap i j x (hImg i hx) (hImg j hy)] with n hn
    exact fun h => hNe (hn.1 h)
  have hh (i j : s) : ∀ᶠ n in atTop, i ≠ j → Disjoint (A.chart n i '' K i) (A.chart n j '' K j) := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    · exact (hPair i j he).mono fun _ h _ => h
  exact Filter.eventually_all.2 (fun i : s => Filter.eventually_all.2 (hh i))

/-- The area on finitely many compact chart pieces is bounded by the
whole moving differential's area. -/
theorem StableCoverAtlas.eventually_sum_compact_area_le (A : StableCoverAtlas E H p)
    (hp : ∀ n, IsCoveringMap (p n))
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (s : Finset ℕ) (K : ℕ → Set ℂ) (hK : ∀ i, IsCompact (K i))
    (hSub : ∀ i, K i ⊆ chartAt ℂ (A.a i) '' A.P i) :
    ∀ᶠ n in atTop, (∑ i ∈ s, ∫⁻ z in K i, ‖pbQD (q n) (A.chart n i) z z‖ₑ) ≤ quadDiffNorm (q n) := by
  let D (i : s) := chartAt ℂ (A.a i) '' A.W i
  have hD (i : s) : IsOpen (D i) := (chartAt ℂ (A.a i)).isOpen_image_of_subset_source (A.openW i) (A.chartW i)
  have hInj (i : s) : ∀ᶠ n in atTop, InjOn (A.chart n i) (D i) := by
    filter_upwards [A.placed_chart i] with n ⟨_, _, hi⟩
    change InjOn (A.chart n i) (chartAt ℂ (A.a i) '' A.W i)
    rwa [A.round i]
  filter_upwards [A.eventually_disjoint_partition_pieces hp s K hK hSub, Filter.eventually_all.2 hInj]
    with n hd hi
  have h := tsum_lintegral_pbQD_le_quadDiffNorm_on (hq n) (fun i : s => A.chart n i)
    (W := fun i : s => K i) hD (fun i => (hK i).isClosed.measurableSet)
    (fun i => (hSub i).trans (image_mono (A.partition_sub i)))
    (fun i z hz => A.holomorphic n i z hz) hi hd
  rw [tsum_fintype] at h
  simp only [ofReal_norm] at h
  change (∑ i ∈ s.attach, ∫⁻ z in K i, ‖pbQD (q n) (A.chart n i) z z‖ₑ) ≤ _ at h
  exact Finset.sum_attach s (fun i => ∫⁻ z in K i, ‖pbQD (q n) (A.chart n i) z z‖ₑ) ▸ h

end Thurston
