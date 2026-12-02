module

public import Thurston.Levy.FiniteCoverMarkPowerCharts
public import Thurston.Topology.FillPuncturedDiscEmbedding
public import TauCeti.Topology.Covering.Proper

@[expose] public section

/-! # A finite regular covering has only isolated removable ends -/

open Set Function Filter Metric Topology TauCeti LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

universe u v

/-- A finite cover is proper over the unmarked target. Thus any cluster
value along the covering domain at an omitted point is marked. -/
theorem finite_cover_cluster_value_mem_marks
    {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    {U : TopologicalSpace.Opens X} {A : Finset Y} {p : U → puncturedOpens A}
    (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
    {g : X → Y} (hEq : ∀ z : U, (p z : Y) = g z)
    {x : X} (hx : x ∉ U) {y : Y} (hy : y ∈ clusterSetOn g U x) :
    y ∈ A := by
  by_contra hY
  let y₀ : puncturedOpens A := ⟨y, hY⟩
  let : LocallyCompactSpace (puncturedOpens A) := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y₀
  let Q := (Subtype.val : U → X) '' (p ⁻¹' K)
  have hQ : IsClosed Q :=
    (((hp.isProperMap fun z => (hFin z).to_subtype).isCompact_preimage hK).image
      continuous_subtype_val).isClosed
  have hQsub : Q ⊆ (U : Set X) := by
    rintro x' ⟨z, _, he⟩
    exact he ▸ z.2
  let J : puncturedOpens A → Y := Subtype.val
  have hJ : IsOpenEmbedding J := (puncturedOpens A).isOpen.isOpenEmbedding_subtypeVal
  have hNy : J '' K ∈ 𝓝 y := by
    rw [← hJ.map_nhds_eq y₀]
    exact mem_map.2 (Filter.mem_of_superset hKy fun z hz => mem_image_of_mem J hz)
  have hFreq := (mem_clusterSetOn_iff_frequently.1 hy) _ hNy
  have hAlong : ∀ᶠ z in 𝓝[(U : Set X)] x, z ∈ (U : Set X) := self_mem_nhdsWithin
  have hIn : ∃ᶠ z in 𝓝[(U : Set X)] x, z ∈ Q := by
    refine (hFreq.and_eventually hAlong).mono fun z hz => ?_
    obtain ⟨w, hw, he⟩ := hz.1
    let z' : U := ⟨z, hz.2⟩
    have hP : p z' = w := Subtype.ext ((hEq z').trans he.symm)
    refine ⟨z', ?_, rfl⟩
    change p z' ∈ K
    rwa [hP]
  exact hIn (nhdsWithin_le_nhds (hQ.isOpen_compl.mem_nhds (fun hm => hx (hQsub hm))))

/-- A boundary point of a finite holomorphic regular covering lies at
the centre of a filled power chart. A punctured neighbourhood belongs
to the cover and the original map has a limit there. -/
theorem finite_cover_boundary_is_removable
    {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y]
    {U : TopologicalSpace.Opens X} {A : Finset Y} {p : U → puncturedOpens A}
    (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
    {g : X → Y} (hEq : ∀ z : U, (p z : Y) = g z)
    (hHol : ∀ z ∈ (U : Set X), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    {x : X} (hxCl : x ∈ closure (U : Set X)) (hx : x ∉ U) :
    (U : Set X) ∈ 𝓝[≠] x ∧ ∃ y ∈ A, Tendsto g (𝓝[≠] x) (𝓝 y) := by
  obtain ⟨y, hy⟩ := clusterSetOn_nonempty (f := g) (K := (univ : Set Y)) isCompact_univ
    (fun _ _ => mem_univ _) hxCl
  have hyA := finite_cover_cluster_value_mem_marks hp hFin hEq hx hy
  let a : A := ⟨y, hyA⟩
  have hpHol (z : U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ p : U → Y) z := by
    rw [show (Subtype.val ∘ p : U → Y) = g ∘ Subtype.val from funext hEq]
    exact (hHol z z.2).comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  obtain ⟨b, hbY, hb₀, hTar, I, C, d, hI, hd, hC, hCHol, hPow, hCover⟩ :=
    exists_finite_cover_power_charts_at_mark a hp hFin hpHol
  let : Finite I := hI
  have hFilled (i : I) : ∃ D : ℂ → X,
      (∀ z : unitDiscPuncturedOpen, D z = (C i z : X)) ∧
      ContinuousOn D (ball 0 1) ∧ InjOn D (ball 0 1) :=
    exists_filled_disc_embedding (Subtype.val ∘ C i)
      (Subtype.val_injective.comp (hC i).injective)
      (fun z => ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (hCHol i z))
  choose D hD hDC hDI using hFilled
  let V := b.source ∩ ⋂ i, b ⁻¹' ball (0 : ℂ) ((1 / 2 : ℝ) ^ d i)
  have hbV : IsOpen V := by
    have hOpen : IsOpen (⋂ i, ball (0 : ℂ) ((1 / 2 : ℝ) ^ d i)) :=
      isOpen_iInter_of_finite fun _ => isOpen_ball
    simpa only [V, preimage_iInter] using b.isOpen_inter_preimage hOpen
  have hyV : y ∈ V := by
    refine ⟨hbY, mem_iInter.2 fun i => ?_⟩
    change b a ∈ ball (0 : ℂ) ((1 / 2 : ℝ) ^ d i)
    rw [hb₀]
    exact mem_ball_self (pow_pos (by norm_num) _)
  let K := ⋃ i, D i '' closedBall (0 : ℂ) (1 / 2)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      ((hDC i).mono (closedBall_subset_ball (by norm_num)))).isClosed
  have hCut (z : U) (hz : g z ∈ V) : (z : X) ∈ K := by
    have hZ : (p z : Y) ∈ b.source := hEq z ▸ hz.1
    obtain ⟨i, w, rfl⟩ := hCover z hZ
    have hW : (w : ℂ) ^ d i ∈ b.target := by
      rw [hTar, mem_ball, dist_zero_right, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa [Metric.mem_ball, dist_zero_right] using w.2.1)
        (hd i).ne'
    have hRead : b (g (C i w)) = (w : ℂ) ^ d i := by
      rw [← hEq, hPow, b.right_inv hW]
    have hBound : ‖(w : ℂ)‖ ^ d i < (1 / 2 : ℝ) ^ d i := by
      have ht := mem_iInter.1 hz.2 i
      simpa [mem_preimage, Metric.mem_ball, dist_zero_right, hRead, norm_pow] using ht
    have hw : (w : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_zero_right]
      by_contra! hn
      exact hBound.not_ge (pow_le_pow_left₀ (by norm_num) hn.le _)
    exact mem_iUnion.2 ⟨i, w, hw, hD i w⟩
  have hAlong : ∀ᶠ z in 𝓝[(U : Set X)] x, z ∈ (U : Set X) := self_mem_nhdsWithin
  have hFreq := ((mem_clusterSetOn_iff_frequently.1 hy) _ (hbV.mem_nhds hyV)).and_eventually hAlong
  have hxK : x ∈ K := by
    by_contra hn
    exact (hFreq.mono (fun z hz => hCut ⟨z, hz.2⟩ hz.1))
      (nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hn))
  obtain ⟨i, w, hw, hwx⟩ := mem_iUnion.1 hxK
  have hwBall : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hw
  have hw₀ : w = 0 := by
    by_contra hn
    have hD' := hD i (⟨w, hwBall, hn⟩ : unitDiscPuncturedOpen)
    exact hx ((hwx.symm.trans hD') ▸ (C i ⟨w, hwBall, hn⟩).2)
  have hx₀ : D i 0 = x := hw₀ ▸ hwx
  have hPatch {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
      D i '' ball (0 : ℂ) r ∈ 𝓝 x :=
    (isOpen_image_of_continuousOn_injOn_surface isOpen_ball
      ((hDC i).mono (ball_subset_ball hr₁)) ((hDI i).mono (ball_subset_ball hr₁))).mem_nhds
      ⟨0, mem_ball_self hr, hx₀⟩
  have hPoint {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hne : D i w ≠ x) :
      D i w ∈ U ∧ g (D i w) = b.symm (w ^ d i) := by
    have hwne : w ≠ 0 := fun h => hne (h.symm ▸ hx₀)
    let z : unitDiscPuncturedOpen := ⟨w, hw, hwne⟩
    rw [hD i z]
    exact ⟨(C i z).2, (hEq (C i z)).symm.trans (hPow i z)⟩
  have hNear {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
      (D i '' ball (0 : ℂ) r) ∩ {x}ᶜ ∈ 𝓝[≠] x :=
    inter_mem (nhdsWithin_le_nhds (hPatch hr hr₁)) self_mem_nhdsWithin
  refine ⟨Filter.mem_of_superset (hNear one_pos le_rfl) ?_, y, hyA, ?_⟩
  · intro x' hx'
    obtain ⟨z, hz, he⟩ := hx'.1
    have hne : D i z ≠ x := he.symm ▸ hx'.2
    exact he ▸ (hPoint hz hne).1
  have hbInv : b.symm 0 = y := by rw [← hb₀]; exact b.left_inv hbY
  have hbCont : ContinuousAt b.symm (0 : ℂ) := by
    apply b.symm.continuousAt
    change (0 : ℂ) ∈ b.target
    rw [hTar]
    exact mem_ball_self one_pos
  have hPowC : Tendsto (fun z : ℂ => b.symm (z ^ d i)) (𝓝 0) (𝓝 y) := by
    have h0 : (0 : ℂ) ^ d i = 0 := zero_pow (hd i).ne'
    let P (z : ℂ) : ℂ := z ^ d i
    have hPC : ContinuousAt P (0 : ℂ) := (continuous_id.pow _).continuousAt
    have hp0 : P 0 = 0 := h0
    have hAt : ContinuousAt b.symm (P 0) := by rw [hp0]; exact hbCont
    have hT : ContinuousAt (b.symm ∘ P) (0 : ℂ) := hAt.comp hPC
    have hLim : Tendsto (b.symm ∘ P) (𝓝 (0 : ℂ)) (𝓝 (b.symm (P 0))) := hT
    rw [hp0, hbInv] at hLim
    exact hLim
  refine tendsto_def.2 fun W hW => ?_
  have hWP := tendsto_def.1 hPowC W hW
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.1 hWP
  refine Filter.mem_of_superset (hNear (lt_min hr one_pos) (min_le_right _ _)) ?_
  rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
  change g (D i z) ∈ W
  rw [(hPoint (ball_subset_ball (min_le_right _ _) hz) hn).2]
  exact hR (ball_subset_ball (min_le_left _ _) hz)

end Thurston

