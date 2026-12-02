module

public import Thurston.Levy.AnnularCollarCapping
public import Thurston.Levy.AnalyticAtlasFilledCore
public import Thurston.MS.LocalInverse
public import TauCeti.Geometry.Manifold.Complex.Analytic

@[expose] public section

/-! # Capping a complementary region by analytic discs -/

open Set Filter Function Metric Topology TopologicalSpace LiZhongQC TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻" => Opens.mk (ball (0 : ℂ) 1) isOpen_ball
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- A map that locally lands in an open subset can be expressed as a map into
that subset, with the same analytic germ. -/
private theorem exists_contMDiffAt_into_opens
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    {x : X} (U : Opens Y) {f : X → Y}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ U) :
    ∃ g : X → U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x ∧ Subtype.val ∘ g =ᶠ[𝓝 x] f := by
  classical
  let g (y : X) : U := if hy : f y ∈ U then ⟨f y, hy⟩ else ⟨f x, h.self_of_nhds⟩
  have he : Subtype.val ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [h] with y hy
    simp [g, hy]
  refine ⟨g, ?_, he⟩
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℂ) 𝓘(ℂ) ω) (U := U) g univ x).1
      (hf.congr_of_eventuallyEq he).contMDiffWithinAt

private theorem inv_transition_symm {a z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : z = a / w) : w = a / z := by
  apply (eq_div_iff hz).2
  rw [mul_comm, (eq_div_iff hw).1 h]

private theorem contMDiffAt_div_const_coord (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => a / w) z := by
  exact ((analyticAt_const.div analyticAt_id hz).contDiffAt).contMDiffAt

variable {X I : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {B : Set X}

/-- Attach analytic discs to a region with analytic collars. In the overlap
with a collar, a cap coordinate is (a/z), so it reverses the parametrisation
of the collar circle. -/
theorem exists_analytic_capping_of_annular_collars
    [Finite I] (C : I → AnnularCappingCollar B) (hB : IsOpen B) (hConn : IsConnected B)
    (hCompact : IsCompact (closure B))
    (hCover : frontier B ⊆ ⋃ i, (C i).image)
    (hSep : Pairwise fun i j => Disjoint ((C i).chart '' (C i).shell) ((C j).chart '' (C j).shell))
    (hHol : ∀ i z, z ∈ annulus (C i).low (C i).high →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C i).chart z)
    {c : I → ℝ} (hMc : ∀ i, (C i).mid < c i) (hcH : ∀ i, c i < (C i).high) :
    let E := annularCappingOpen C hB
    ∃ (φ : I → 𝔻* → E) (V : Opens E) (atlas : ChartedSpace ℂ (PunctureFilling φ)),
      letI := atlas
      T2Space (PunctureFilling φ) ∧ CompactSpace (PunctureFilling φ) ∧
      ConnectedSpace (PunctureFilling φ) ∧ IsManifold 𝓘(ℂ) ω (PunctureFilling φ) ∧
      (∀ x ∈ closure B, ∃ y : V, (y.1 : X) = x) ∧
      (∀ i z, z ∈ annulus (C i).low (c i) →
        ∃ (y : V) (w : 𝔻), (y.1 : X) = (C i).chart z ∧
          (w : ℂ) = ((C i).low : ℂ) / z ∧
          PunctureFilling.incl φ y.1 = PunctureFilling.disc φ i w) ∧
      (∀ y : V, (y.1 : X) ∈ B ∨ ∃ i z, z ∈ annulus (C i).low (c i) ∧
        (C i).chart z = (y.1 : X)) ∧
      (∀ i (y : V) (w : 𝔻),
        PunctureFilling.disc φ i w = PunctureFilling.incl φ y.1 →
        ∃ z ∈ annulus (C i).low (c i), (C i).chart z = (y.1 : X) ∧
          (w : ℂ) = ((C i).low : ℂ) / z) ∧
      (∀ p : PunctureFilling φ,
        p ∈ range (PunctureFilling.incl φ ∘ (Subtype.val : V → E)) ∨
          ∃ i, p ∈ range (PunctureFilling.disc φ i)) ∧
      (Pairwise fun i j => Disjoint (range (PunctureFilling.disc φ i))
        (range (PunctureFilling.disc φ j))) ∧
      IsOpenEmbedding (PunctureFilling.incl φ ∘ (Subtype.val : V → E)) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (PunctureFilling.incl φ ∘ (Subtype.val : V → E)) ∧
      ∀ i, IsOpenEmbedding (PunctureFilling.disc φ i) ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : 𝔻 => PunctureFilling.disc φ i z) := by
  classical
  let E := annularCappingOpen C hB
  obtain ⟨φ, hφ, hφRange, hφSep, hInv, hT2, hYComp, hYConn⟩ :=
    exists_compact_punctureFilling_of_annular_collars C hB hConn hCompact hCover hSep hMc hcH
  let D (i : I) := annulus (C i).low (C i).high
  let D' (i : I) := annulus (C i).low (c i)
  have hDD (i : I) : D' i ⊆ D i := annulus_subset_annulus le_rfl (hcH i).le
  let S : Set X := B ∪ ⋃ i, (C i).chart '' D' i
  have hOpen (i : I) : IsOpen ((C i).chart '' D' i) := by
    have he : (C i).chart '' D' i = (fun z : ↥(D i) => (C i).chart z) ''
        ((Subtype.val : ↥(D i) → ℂ) ⁻¹' D' i) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hDD i hz⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [he]
    exact (C i).openEmbedding.isOpenMap _ ((isOpen_annulus _ _).preimage continuous_subtype_val)
  have hSO : IsOpen S := hB.union (isOpen_iUnion hOpen)
  have hSE : S ⊆ (E : Set X) := union_subset_union_right B
    (iUnion_mono fun i => image_mono (hDD i))
  let V : Opens E :=
    ⟨(Subtype.val : E → X) ⁻¹' S, hSO.preimage continuous_subtype_val⟩
  have hVcomp : closure B ⊆ S := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 (hCover
        (show x ∈ frontier B from ⟨hx, fun hi => hxB (interior_subset hi)⟩))
      have hZ : ‖z‖ ≤ (C i).mid := by
        by_contra! h
        have hOutG : (C i).chart '' annulus (C i).mid (C i).high ∈ 𝓝 x := by
          rw [← he]
          have hpre : IsOpen ((Subtype.val : ↥(D i) → ℂ) ⁻¹'
              annulus (C i).mid (C i).high) := (isOpen_annulus _ _).preimage continuous_subtype_val
          exact mem_of_superset
            (((C i).openEmbedding.isOpenMap _ hpre).mem_nhds ⟨⟨z, hz⟩, ⟨h, hz.2⟩, rfl⟩)
            (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩)
        obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hx _ hOutG
        exact (C i).outer w hw.1.le hw.2.le hy
      exact Or.inr (mem_iUnion.2 ⟨i, z, ⟨hz.1, hZ.trans_lt (hMc i)⟩, he⟩)
  have hLoc (i : I) (z : ℂ) (hz : z ∈ D' i) :
      ∃ w : 𝔻*, (φ i w : X) = (C i).chart z ∧ (w : ℂ) = ((C i).low : ℂ) / z := by
    have hR : (C i).chart z ∈ Subtype.val '' range (φ i) := by
      rw [hφRange i]
      exact mem_image_of_mem _ (hDD i hz)
    obtain ⟨_, ⟨w, rfl⟩, hEq⟩ := hR
    have h := hInv i w z (hDD i hz) hEq hz.2
    have hz₀ := norm_pos_iff.1 ((C i).low_pos.trans hz.1)
    have hw₀ : (w : ℂ) ≠ 0 := w.2.2
    exact ⟨w, hEq, inv_transition_symm hz₀ hw₀ h⟩
  have hOverlap (i : I) (x : V) (y : 𝔻)
      (he : PunctureFilling.disc φ i y = PunctureFilling.incl φ x.1) :
      ∃ z : ℂ, z ∈ D' i ∧ (C i).chart z = (x.1 : X) ∧
        (y : ℂ) = ((C i).low : ℂ) / z := by
    obtain ⟨w, hw, hEq⟩ := PunctureFilling.disc_eq_incl_iff.1 he
    have hx : (x.1 : X) ∈ (C i).image := by
      rw [← hφRange i]
      exact ⟨φ i w, mem_range_self w, congrArg Subtype.val hEq⟩
    obtain ⟨z, hz, hzEq⟩ := hx
    have hz' : z ∈ D' i := by
      refine ⟨hz.1, ?_⟩
      rcases x.2 with hxB | hxU
      · exact (lt_of_not_ge fun h => (C i).outer z h hz.2.le (hzEq ▸ hxB)).trans (hMc i)
      · obtain ⟨j, u, hu, huEq⟩ := mem_iUnion.1 hxU
        by_cases hij : i = j
        · subst j
          have h := (C i).injOn ⟨hz.1.le, hz.2.le⟩
            ⟨hu.1.le, (hDD i hu).2.le⟩ (hzEq.trans huEq.symm)
          exact h ▸ hu.2
        · exact (Set.disjoint_left.1 (hSep hij) ⟨z, ⟨hz.1.le, hz.2.le⟩, hzEq⟩
            ⟨u, ⟨hu.1.le, (hDD j hu).2.le⟩, huEq⟩).elim
    obtain ⟨w', hW, hW'⟩ := hLoc i z hz'
    have hww : w = w' := (hφ i).injective (Subtype.ext
      ((congrArg Subtype.val hEq).trans (hzEq.symm.trans hW.symm)))
    exact ⟨z, hz', hzEq, (congrArg Subtype.val hw).symm.trans
      ((congrArg Subtype.val hww).trans hW')⟩
  have hToDisc (i : I) (x : V) (y : 𝔻)
      (he : PunctureFilling.incl φ x.1 = PunctureFilling.disc φ i y) :
      ∃ T : V → 𝔻, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧
        PunctureFilling.disc φ i ∘ T =ᶠ[𝓝 x] PunctureFilling.incl φ ∘ Subtype.val := by
    obtain ⟨z, hz, hzEq, hyEq⟩ := hOverlap i x y he.symm
    have hN : D i ∈ 𝓝 z := (isOpen_annulus _ _).mem_nhds (hDD i hz)
    have hSub : D i ⊆ (C i).shell := fun _ hw => ⟨hw.1.le, hw.2.le⟩
    have hInj : InjOn (C i).chart (D i) := (C i).injOn.mono hSub
    obtain ⟨s, hs, hsL, hsR⟩ := MS.exists_holomorphic_localInverse
      (mem_of_superset hN (hHol i)) ⟨D i, hN, hInj⟩
    have hsZ : s (x.1 : X) = z := hzEq ▸ hsL.self_of_nhds
    have hSa : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω s (x.1 : X) := by
      rw [← hzEq]
      exact (contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 hs
    let inc : V → X := (Subtype.val : E → X) ∘ (Subtype.val : V → E)
    have hInc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inc :=
      contMDiff_subtype_val.comp contMDiff_subtype_val
    let F (w : V) := ((C i).low : ℂ) / s (inc w)
    have hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F x := by
      apply (contMDiffAt_div_const_coord _ _).comp x (hSa.comp x (hInc x))
      simpa only [inc, comp_apply, hsZ] using norm_pos_iff.1 ((C i).low_pos.trans hz.1)
    have hFx : F x = (y : ℂ) := by simp only [F, inc, comp_apply, hsZ, hyEq]
    obtain ⟨T, hT, hTE⟩ := exists_contMDiffAt_into_opens 𝔻 hF
      (hF.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hFx.symm ▸ y.2)))
    refine ⟨T, hT, ?_⟩
    have hDomain : ∀ᶠ w in 𝓝 x, s (inc w) ∈ D' i :=
      (hSa.comp x (hInc x)).continuousAt.preimage_mem_nhds
        ((isOpen_annulus _ _).mem_nhds (by simpa only [inc, comp_apply, hsZ] using hz))
    have hRight : ∀ᶠ w in 𝓝 x, (C i).chart (s (inc w)) = inc w := by
      rw [hzEq] at hsR
      exact (hInc x).continuousAt.eventually hsR
    filter_upwards [hDomain, hRight, hTE] with w hw hEq hwE
    obtain ⟨u, hu, hU⟩ := hLoc i (s (inc w)) hw
    have hW : φ i u = w.1 := Subtype.ext (hu.trans hEq)
    have hTU : inclusion sdiff_subset u = T w := Subtype.ext (hU.trans hwE.symm)
    exact (PunctureFilling.disc_eq_incl_iff.2 ⟨u, hTU, hW⟩)
  have hToCore (i : I) (y : 𝔻) (x : V)
      (he : PunctureFilling.disc φ i y = PunctureFilling.incl φ x.1) :
      ∃ T : 𝔻 → V, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T y ∧
        (PunctureFilling.incl φ ∘ Subtype.val) ∘ T =ᶠ[𝓝 y] PunctureFilling.disc φ i := by
    obtain ⟨z, hz, hzEq, hyEq⟩ := hOverlap i x y he
    have hLow : ((C i).low : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (C i).low_pos.ne'
    have hy₀ : (y : ℂ) ≠ 0 := by
      rw [hyEq]
      exact div_ne_zero hLow (norm_pos_iff.1 ((C i).low_pos.trans hz.1))
    have hzInv := inv_transition_symm hy₀ (norm_pos_iff.1 ((C i).low_pos.trans hz.1)) hyEq
    let W (w : 𝔻) := ((C i).low : ℂ) / (w : ℂ)
    have hW : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω W y :=
      (contMDiffAt_div_const_coord _ hy₀).comp y (contMDiff_subtype_val y)
    have hWy : W y = z := hzInv.symm
    have hDom : ∀ᶠ w in 𝓝 y, W w ∈ D' i :=
      hW.continuousAt.preimage_mem_nhds ((isOpen_annulus _ _).mem_nhds (hWy.symm ▸ hz))
    let F (w : 𝔻) := (C i).chart (W w)
    have hHa : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (C i).chart z :=
      (contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2
        (mem_of_superset ((isOpen_annulus _ _).mem_nhds (hDD i hz)) (hHol i))
    have hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F y := (hWy.symm ▸ hHa).comp y hW
    have hS : ∀ᶠ w in 𝓝 y, F w ∈ S := hDom.mono fun w hw =>
      Or.inr (mem_iUnion.2 ⟨i, W w, hw, rfl⟩)
    obtain ⟨G, hG, hGE⟩ := exists_contMDiffAt_into_opens E hF (hS.mono fun w hw => hSE hw)
    obtain ⟨T, hT, hTE⟩ := exists_contMDiffAt_into_opens V hG (by
      filter_upwards [hS, hGE] with w hw hEq
      have hEq' : (G w : X) = F w := hEq
      change (G w : X) ∈ S
      rwa [hEq'])
    refine ⟨T, hT, ?_⟩
    filter_upwards [hDom, hGE, hTE,
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds (show (y : ℂ) ∈ ({0} : Set ℂ)ᶜ from hy₀))]
      with w hw hWe hTe hw₀
    obtain ⟨u, hu, huEq⟩ := hLoc i (W w) hw
    have hUW : inclusion sdiff_subset u = w := Subtype.ext (by
      rw [huEq, show W w = ((C i).low : ℂ) / (w : ℂ) from rfl]
      field_simp [hLow, show (w : ℂ) ≠ 0 from hw₀])
    have hU : φ i u = (T w).1 := Subtype.ext (hu.trans (hWe.symm.trans (congrArg Subtype.val hTe).symm))
    exact (PunctureFilling.disc_eq_incl_iff.2 ⟨u, hUW, hU⟩).symm
  have hECover (x : E) : x ∈ V ∨ ∃ i, x ∈ range (φ i) := by
    rcases x.2 with hxB | hxU
    · exact Or.inl (Or.inl hxB)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
      obtain ⟨y, hy, he⟩ : (x : X) ∈ Subtype.val '' range (φ i) :=
        (hφRange i).symm ▸ hi
      exact Or.inr ⟨i, (Subtype.ext he : y = x) ▸ hy⟩
  obtain ⟨A, hA, hIncl, hCap⟩ :=
    exists_analytic_atlas_punctureFilling_of_open_core V φ hφ hφSep hECover hToDisc hToCore
  have hYCover (p : PunctureFilling φ) :
      p ∈ range (PunctureFilling.incl φ ∘ (Subtype.val : V → E)) ∨
        ∃ i, p ∈ range (PunctureFilling.disc φ i) := by
    induction p using PunctureFilling.induction with
    | incl x =>
      rcases hECover x with hx | ⟨i, w, rfl⟩
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨i, inclusion sdiff_subset w, PunctureFilling.disc_inclusion i w⟩
    | center i => exact Or.inr ⟨i, 0, PunctureFilling.disc_zero i⟩
  have hVCore (y : V) :
      (y.1 : X) ∈ B ∨ ∃ i z, z ∈ D' i ∧ (C i).chart z = (y.1 : X) := by
    rcases y.2 with h | h
    · exact Or.inl h
    · obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h
      exact Or.inr ⟨i, z, hz, he⟩
  refine ⟨φ, V, A, hT2, hYComp, hYConn, hA, ?_, ?_, hVCore, hOverlap, hYCover,
    disjoint_ranges_fillingDiscs φ hφSep, ?_, hIncl, ?_⟩
  · intro x hx
    exact ⟨⟨⟨x, hSE (hVcomp hx)⟩, hVcomp hx⟩, rfl⟩
  · intro i z hz
    have hzS : (C i).chart z ∈ S := Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩)
    obtain ⟨w, hw, hwEq⟩ := hLoc i z hz
    refine ⟨⟨⟨(C i).chart z, hSE hzS⟩, hzS⟩, inclusion sdiff_subset w, rfl, hwEq, ?_⟩
    exact (PunctureFilling.disc_eq_incl_iff.2 ⟨w, rfl, Subtype.ext hw⟩).symm
  · exact (PunctureFilling.isOpenEmbedding_incl fun i => (hφ i).continuous).comp
      V.isOpen.isOpenEmbedding_subtypeVal
  · intro i
    exact ⟨PunctureFilling.isOpenEmbedding_disc (fun j => (hφ j).continuous) (hφ i), hCap i⟩

end Thurston
