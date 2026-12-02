module

public import Thurston.Levy.PunctureFillingCharts
public import Thurston.Topology.AnnularEndHomeomorph
public import Thurston.Topology.RoundBand

@[expose] public section

/-! # Topological capping of a region along finitely many annular collars -/

open Set Metric Function Filter Topology TopologicalSpace LiZhongQC TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- A closed shell for an annular collar has its middle circle on the
frontier, with the inner open part inside the region being capped. -/
structure AnnularCappingCollar
    {X : Type*} [TopologicalSpace X] (B : Set X) where
  low : ℝ
  mid : ℝ
  high : ℝ
  low_pos : 0 < low
  low_lt_mid : low < mid
  mid_lt_high : mid < high
  chart : ℂ → X
  continuousOn : ContinuousOn chart {z | low ≤ ‖z‖ ∧ ‖z‖ ≤ high}
  injOn : InjOn chart {z | low ≤ ‖z‖ ∧ ‖z‖ ≤ high}
  openEmbedding : IsOpenEmbedding (fun z : ↥(annulus low high) => chart z)
  inner : MapsTo chart (annulus low mid) B
  outer : ∀ z, mid ≤ ‖z‖ → ‖z‖ ≤ high → chart z ∉ B

namespace AnnularCappingCollar

variable {X : Type*} [TopologicalSpace X] {B : Set X}

def shell (C : AnnularCappingCollar B) := {z : ℂ | C.low ≤ ‖z‖ ∧ ‖z‖ ≤ C.high}

theorem isCompact_shell (C : AnnularCappingCollar B) : IsCompact C.shell := by
  have hC : C.shell = closedBall 0 C.high ∩ (ball 0 C.low)ᶜ := by
    ext z
    simp [shell, not_lt, and_comm]
  rw [hC]
  exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

def image (C : AnnularCappingCollar B) := C.chart '' annulus C.low C.high

theorem isOpen_image (C : AnnularCappingCollar B) : IsOpen C.image := by
  rw [show C.image = range (fun z : ↥(annulus C.low C.high) => C.chart z) from image_eq_range C.chart _]
  exact C.openEmbedding.isOpen_range

theorem image_subset_shell_image (C : AnnularCappingCollar B) :
    C.image ⊆ C.chart '' C.shell :=
  image_mono fun _ hz => ⟨hz.1.le, hz.2.le⟩

end AnnularCappingCollar

variable {X I : Type*} [TopologicalSpace X] [T2Space X] {B : Set X}

/-- The old domain carrying the annular ends used in the puncture filling. -/
def annularCappingOpen (C : I → AnnularCappingCollar B) (hB : IsOpen B) : Opens X :=
  ⟨B ∪ ⋃ i, (C i).image, hB.union (isOpen_iUnion fun i => (C i).isOpen_image)⟩

/-- Reparametrize each annular end by a punctured disc and add one centre.
The end reparametrization is complex inversion in a neighborhood of
every original boundary circle. -/
theorem exists_compact_punctureFilling_of_annular_collars
    [Finite I] (C : I → AnnularCappingCollar B) (hB : IsOpen B) (hConn : IsConnected B)
    (hCompact : IsCompact (closure B))
    (hCover : frontier B ⊆ ⋃ i, (C i).image)
    (hSep : Pairwise fun i j => Disjoint ((C i).chart '' (C i).shell) ((C j).chart '' (C j).shell))
    {c : I → ℝ} (hMc : ∀ i, (C i).mid < c i) (hcH : ∀ i, c i < (C i).high) :
    let E := annularCappingOpen C hB
    ∃ (φ : I → 𝔻* → E),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (∀ i, Subtype.val '' range (φ i) = (C i).image) ∧
      (Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
      (∀ i (z : 𝔻*) (w : ℂ), w ∈ annulus (C i).low (C i).high →
        (φ i z : X) = (C i).chart w → ‖w‖ < c i →
        w = ((C i).low : ℂ) / (z : ℂ)) ∧
      T2Space (PunctureFilling φ) ∧ CompactSpace (PunctureFilling φ) ∧ ConnectedSpace (PunctureFilling φ) := by
  classical
  let E := annularCappingOpen C hB
  have hE : (E : Set X) = B ∪ ⋃ i, (C i).image := rfl
  have hEnd (i : I) : (C i).image ⊆ (E : Set X) := by
    rw [hE]
    exact (subset_iUnion (fun j => (C j).image) i).trans subset_union_right
  have hCl : closure B ⊆ (E : Set X) := by
    intro x hx
    rw [hE]
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (hCover ⟨hx, fun hi => hxB (interior_subset hi)⟩)
  let ρ (i : I) := ((C i).high - c i) / 2
  have hρ (i : I) : 0 < ρ i := by dsimp [ρ]; linarith [hcH i]
  have hD : annulus 0 1 = ball (0 : ℂ) 1 \ {0} := by
    ext z
    simp [annulus, norm_pos_iff, and_comm]
  let convertDisc : 𝔻* ≃ₜ ↥(annulus 0 1) := Homeomorph.setCongr hD.symm
  choose e heRadius heAnalytic using fun i =>
    exists_annular_end_homeomorph (C i).low_pos ((C i).low_lt_mid.trans (hMc i)) (hcH i)
  let α (i : I) := convertDisc.trans (e i)
  let φ (i : I) (z : 𝔻*) : E :=
    ⟨(C i).chart (α i z), hEnd i (mem_image_of_mem _ (α i z).2)⟩
  have hφ (i : I) : IsOpenEmbedding (φ i) := by
    exact IsOpenEmbedding.of_comp (φ i) E.isOpen.isOpenEmbedding_subtypeVal
      ((C i).openEmbedding.comp (α i).isOpenEmbedding)
  have hRange (i : I) : Subtype.val '' range (φ i) = (C i).image := by
    rw [← range_comp, show (C i).image = _ from image_eq_range (C i).chart _]
    exact (α i).surjective.range_comp (fun z => (C i).chart z)
  have hPair : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.1 (hSep hij)
      ((C i).image_subset_shell_image (hRange i ▸ mem_image_of_mem Subtype.val hx))
      ((C j).image_subset_shell_image (hRange j ▸ mem_image_of_mem Subtype.val hy))
  have hR (i : I) (z : 𝔻*) :
      ‖(α i z : ℂ)‖ = min ((C i).low / ‖(z : ℂ)‖) ((C i).high - ρ i * ‖(z : ℂ)‖) :=
    heRadius i (convertDisc z)
  refine ⟨φ, hφ, hRange, hPair, ?_, ?_, ?_, ?_⟩
  · intro i z w hw hEq hwc
    have heq : (α i z : ℂ) = w :=
      (C i).injOn ⟨(α i z).2.1.le, (α i z).2.2.le⟩ ⟨hw.1.le, hw.2.le⟩ hEq
    rw [← heq]
    exact heAnalytic i (convertDisc z) (by simpa only [show (e i (convertDisc z) : ℂ) = w from heq] using hwc)
  · apply PunctureFilling.t2Space (φ := φ) (fun i => (hφ i).continuous) (fun i => (hφ i).isOpenMap)
    · intro i x
      have hEscape : ∃ s, (C i).mid < s ∧ s < (C i).high ∧
          (x : X) ∉ (C i).chart '' {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ ≤ (C i).high} := by
        by_cases hx : (x : X) ∈ (C i).chart '' (C i).shell
        · obtain ⟨z, hz, hzEq⟩ := hx
          have hzB : ‖z‖ < (C i).high := by
            by_contra! h
            have hzH : ‖z‖ = (C i).high := le_antisymm hz.2 h
            have hxE : (x : X) ∈ (E : Set X) := x.2
            rw [hE] at hxE
            rcases hxE with hxB | hxU
            · exact (C i).outer z (hzH ▸ (C i).mid_lt_high.le) hz.2 (hzEq ▸ hxB)
            · obtain ⟨j, w, hw, hwEq⟩ := mem_iUnion.1 hxU
              by_cases hij : i = j
              · subst j
                have heq := (C i).injOn hz ⟨hw.1.le, hw.2.le⟩ (hzEq.trans hwEq.symm)
                exact (not_lt_of_ge h) (heq ▸ hw.2)
              · exact Set.disjoint_left.1 (hSep hij) ⟨z, hz, hzEq⟩ ⟨w, ⟨hw.1.le, hw.2.le⟩, hwEq⟩
          obtain ⟨s, hs, hsb⟩ := exists_between (max_lt (C i).mid_lt_high hzB)
          refine ⟨s, (le_max_left _ _).trans_lt hs, hsb, ?_⟩
          rintro ⟨w, hw, hwEq⟩
          have heq := (C i).injOn hz
            ⟨((C i).low_lt_mid.trans ((le_max_left _ _).trans_lt hs)).le.trans hw.1, hw.2⟩
            (hzEq.trans hwEq.symm)
          exact (not_lt_of_ge hw.1) (heq ▸ ((le_max_right (C i).mid ‖z‖).trans_lt hs))
        · obtain ⟨s, hs, hsb⟩ := exists_between (C i).mid_lt_high
          refine ⟨s, hs, hsb, ?_⟩
          rintro ⟨w, hw, hwEq⟩
          exact hx ⟨w, ⟨((C i).low_lt_mid.trans hs).le.trans hw.1, hw.2⟩, hwEq⟩
      obtain ⟨s, hs, hsb, hx⟩ := hEscape
      let H : Set X := (C i).chart '' {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ ≤ (C i).high}
      have hHsub : {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ ≤ (C i).high} ⊆ (C i).shell :=
        fun _ hz => ⟨((C i).low_lt_mid.trans hs).le.trans hz.1, hz.2⟩
      have hHcompact : IsCompact H := by
        apply IsCompact.image_of_continuousOn _ ((C i).continuousOn.mono hHsub)
        have hCr : {z : ℂ | s ≤ ‖z‖ ∧ ‖z‖ ≤ (C i).high} =
            closedBall 0 (C i).high ∩ (ball 0 s)ᶜ := by
          ext z
          simp [not_lt, and_comm]
        rw [hCr]
        exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
      have hspos : 0 < s := (C i).low_pos.trans ((C i).low_lt_mid.trans hs)
      let δ := min ((C i).low / s) (((C i).high - s) / ρ i)
      have hδ : 0 < δ := lt_min (div_pos (C i).low_pos hspos)
        (div_pos (sub_pos.2 hsb) (hρ i))
      apply disjoint_of_disjoint_of_mem (s := (Subtype.val : E → X) ⁻¹' Hᶜ)
        (t := (Subtype.val : E → X) ⁻¹' H)
      · exact Set.disjoint_left.2 fun _ hx hy => hx hy
      · exact (hHcompact.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx
      · apply Filter.mem_map.2
        apply mem_of_superset (Filter.preimage_mem_comap (Metric.ball_mem_nhds (0 : ℂ) hδ))
        intro z hz
        have hzn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 (by
          have h := z.2.2
          simpa using h)
        have hzδ := mem_ball_zero_iff.1 hz
        have hz₁ : s ≤ (C i).low / ‖(z : ℂ)‖ := (le_div_iff₀ hzn).2
          (by calc
            s * ‖(z : ℂ)‖ ≤ s * ((C i).low / s) :=
              mul_le_mul_of_nonneg_left (hzδ.le.trans (min_le_left _ _)) hspos.le
            _ = (C i).low := by field_simp [hspos.ne'])
        have hz₂ : s ≤ (C i).high - ρ i * ‖(z : ℂ)‖ := by
          have h := (le_div_iff₀ (hρ i)).1 (hzδ.le.trans (min_le_right _ _))
          linarith
        exact ⟨α i z, ⟨(hR i z).symm ▸ le_min hz₁ hz₂, (α i z).2.2.le⟩, rfl⟩
    · intro i j hij
      apply disjoint_of_disjoint_of_mem (hPair hij) <;> exact range_mem_map
  · apply PunctureFilling.compactSpace (φ := φ) (r := 1 / 2) (by norm_num)
    let p (i : I) := max (C i).mid ((C i).high - ρ i * (1 / 2))
    have hp (i : I) : p i < (C i).high := max_lt (C i).mid_lt_high (by
      dsimp [ρ]
      linarith [hcH i])
    let S (i : I) := {z : ℂ | (C i).mid ≤ ‖z‖ ∧ ‖z‖ ≤ p i}
    have hSdom (i : I) : S i ⊆ annulus (C i).low (C i).high :=
      fun _ hz => ⟨(C i).low_lt_mid.trans_le hz.1, hz.2.trans_lt (hp i)⟩
    have hScomp (i : I) : IsCompact (S i) := by
      have hEq : S i = closedBall 0 (p i) ∩ (ball 0 (C i).mid)ᶜ := by
        ext z
        simp [S, not_lt, and_comm]
      rw [hEq]
      exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
    let L := closure B ∪ ⋃ i, (C i).chart '' S i
    have hLc : IsCompact L := hCompact.union (isCompact_iUnion fun i =>
      (hScomp i).image_of_continuousOn ((C i).continuousOn.mono
        (fun _ hz => ⟨(hSdom i hz).1.le, (hSdom i hz).2.le⟩)))
    have hLE : L ⊆ (E : Set X) := union_subset hCl
      (iUnion_subset fun i => (image_mono (hSdom i)).trans (hEnd i))
    have hLE' : IsCompact ((Subtype.val : E → X) ⁻¹' L) :=
      IsInducing.subtypeVal.isCompact_preimage' hLc (Subtype.range_coe.symm ▸ hLE)
    refine hLE'.of_isClosed_subset (isOpen_iUnion fun i =>
      (hφ i).isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)).isClosed_compl ?_
    intro x hx
    have hxE : (x : X) ∈ (E : Set X) := x.2
    rw [hE] at hxE
    rcases hxE with hxB | hxU
    · exact Or.inl (subset_closure hxB)
    · obtain ⟨i, w, hw, hwEq⟩ := mem_iUnion.1 hxU
      let z := (α i).symm ⟨w, hw⟩
      have hz : α i z = ⟨w, hw⟩ := (α i).apply_symm_apply _
      have hφz : φ i z = x := Subtype.ext (by rw [show (φ i z : X) = (C i).chart (α i z) from rfl, hz]; exact hwEq)
      have hzn : (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖ := le_of_not_gt fun hl =>
        hx (mem_iUnion.2 ⟨i, z, hl, hφz⟩)
      by_cases hMid : ‖w‖ < (C i).mid
      · exact Or.inl (subset_closure (hwEq ▸ (C i).inner ⟨hw.1, hMid⟩))
      · have hUpper : ‖w‖ ≤ (C i).high - ρ i * (1 / 2) := by
          have hBound := min_le_right ((C i).low / ‖(z : ℂ)‖) ((C i).high - ρ i * ‖(z : ℂ)‖)
          rw [← hR i z, hz] at hBound
          linarith [mul_le_mul_of_nonneg_left hzn (hρ i).le]
        exact Or.inr (mem_iUnion.2 ⟨i, w, ⟨le_of_not_gt hMid, hUpper.trans (le_max_right _ _)⟩, hwEq⟩)
  · have hEach (i : I) : IsConnected ((C i).image) :=
      ((isPathConnected_round_annulus (C i).low_pos
        ((C i).low_lt_mid.trans (C i).mid_lt_high)).image'
        ((C i).continuousOn.mono fun _ hz => ⟨hz.1.le, hz.2.le⟩)).isConnected
    have hMeet (i : I) : (B ∩ (C i).image).Nonempty := by
      obtain ⟨w, hw⟩ := (isPathConnected_round_annulus (C i).low_pos (C i).low_lt_mid).nonempty
      exact ⟨(C i).chart w, (C i).inner hw,
        mem_image_of_mem _ ⟨hw.1, hw.2.trans (C i).mid_lt_high⟩⟩
    obtain ⟨x, hx⟩ := hConn.nonempty
    have hxE : x ∈ (E : Set X) := hE.symm ▸ Or.inl hx
    let E' := connectedComponentIn (E : Set X) x
    have hBE : B ⊆ (E : Set X) := hE.symm ▸ subset_union_left
    have hBE' : B ⊆ E' := hConn.isPreconnected.subset_connectedComponentIn hx hBE
    have hUE' (i : I) : (C i).image ⊆ E' := by
      obtain ⟨w, hwB, hwI⟩ := hMeet i
      have h := (hEach i).isPreconnected.subset_connectedComponentIn hwI (hEnd i)
      rwa [← connectedComponentIn_eq (hBE' hwB)] at h
    have hCon : IsConnected (E : Set X) := by
      have hEq : (E : Set X) = E' := Subset.antisymm
        (hE.symm ▸ union_subset hBE' (iUnion_subset hUE')) (connectedComponentIn_subset _ _)
      rw [hEq]
      exact isConnected_connectedComponentIn_iff.2 hxE
    let : ConnectedSpace E := isConnected_iff_connectedSpace.1 hCon
    exact PunctureFilling.connectedSpace (φ := φ)

end Thurston
