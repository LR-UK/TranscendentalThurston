module

public import Thurston.Topology.JordanDisc
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import LiZhongQC.Ch01.S02_DoublyConnected

@[expose] public section

/-! # The region between two nested Jordan curves is doubly connected (band, route A)

Let `C₁`, `C₂` be Jordan curves in `ℂ` with `C₂` inside `C₁` (in `filledHull C₁ \ C₁`). The
**ring region** `Ω = (filledHull C₁ \ C₁) \ filledHull C₂` is a doubly connected domain in the
sense of Li–Zhong (`IsDoublyConnected`: open, connected, and its complement in `ℂ̂` has exactly two
components). Hence `thm2_1_canonical_form` makes it conformally a round annulus or a punctured disc.

* `isConnected_ringRegion`: by Janiszewski's theorem (Tau Ceti), with `S = filledHull C₂` and
  `T = C₁`. Neither separates two points of `Ω`, so neither does `S ∪ T`. The component of
  `(S ∪ T)ᶜ` through a point of `Ω` stays inside `C₁`, so it is `Ω`.
* `isDoublyConnected_ringRegion`: the complement of `Ω` in `ℂ̂` is the disjoint union of the
  closed connected sets `filledHull C₂` and the closure of the outside of `C₁`, which contains `∞`.
* `natCard_connectedComponents_eq_two`: a space that is the union of two disjoint, closed,
  nonempty, preconnected sets has exactly two components.
-/

open Set Metric Filter Topology TauCeti

noncomputable section

namespace Thurston

/-- A space covered by two disjoint, closed, nonempty, preconnected sets has two components. -/
theorem natCard_connectedComponents_eq_two {Z : Type*} [TopologicalSpace Z] {K₁ K₂ : Set Z}
    (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (hc₁ : IsPreconnected K₁) (hc₂ : IsPreconnected K₂)
    {x₁ x₂ : Z} (hx₁ : x₁ ∈ K₁) (hx₂ : x₂ ∈ K₂) (hdisj : Disjoint K₁ K₂)
    (hcov : K₁ ∪ K₂ = univ) : Nat.card (ConnectedComponents Z) = 2 := by
  have hK₁c : K₁ᶜ = K₂ := by
    ext z; constructor
    · intro hz; have : z ∈ K₁ ∪ K₂ := hcov ▸ mem_univ z
      exact this.resolve_left hz
    · intro hz h; exact disjoint_left.1 hdisj h hz
  have hclo₁ : IsClopen K₁ := ⟨h₁, by rw [← isClosed_compl_iff, hK₁c]; exact h₂⟩
  have hclo₂ : IsClopen K₂ := by rw [← hK₁c]; exact hclo₁.compl
  -- the component of a point of `Kᵢ` is `Kᵢ`
  have hcomp : ∀ {K : Set Z} {x : Z}, IsClopen K → IsPreconnected K → x ∈ K →
      connectedComponent x = K := fun hK hKc hx =>
    Subset.antisymm (hK.connectedComponent_subset hx) (hKc.subset_connectedComponent hx)
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk x₁, ConnectedComponents.mk x₂, fun h => ?_,
    eq_univ_of_forall fun c => ?_⟩
  · rw [ConnectedComponents.coe_eq_coe, hcomp hclo₁ hc₁ hx₁, hcomp hclo₂ hc₂ hx₂] at h
    have h12 : x₁ ∈ K₂ := h ▸ hx₁
    exact disjoint_left.1 hdisj hx₁ h12
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    have hz : z ∈ K₁ ∪ K₂ := hcov ▸ mem_univ z
    rcases hz with hz | hz
    · left; rw [ConnectedComponents.coe_eq_coe, hcomp hclo₁ hc₁ hz, hcomp hclo₁ hc₁ hx₁]
    · right; rw [mem_singleton_iff, ConnectedComponents.coe_eq_coe, hcomp hclo₂ hc₂ hz,
        hcomp hclo₂ hc₂ hx₂]

/-- The region between `C₁` and an inner curve `C₂`. -/
def ringRegion (C₁ C₂ : Set ℂ) : Set ℂ := (filledHull C₁ \ C₁) \ filledHull C₂

variable {C₁ C₂ : Set ℂ}

theorem rank_lt : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two

/-- The filled hull of a Jordan curve is compact. -/
theorem isCompact_filledHull_of_isJordanCurve (hC : IsJordanCurve C₁) :
    IsCompact (filledHull C₁) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_filledHull.2 hC.isCompact.isBounded)
  rw [← hC.closure_filledHull_sdiff]; exact isClosed_closure

/-- An inner curve has its filled hull inside the outer curve. -/
theorem filledHull_subset_inside (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) : filledHull C₂ ⊆ filledHull C₁ \ C₁ := by
  -- `C₁` is connected and misses `C₂`, so it lies in one complementary component of `C₂`
  have hC₁C₂ : Disjoint C₁ C₂ := disjoint_left.2 fun x hx hx2 => (hin hx2).2 hx
  have hsub : C₁ ⊆ (filledHull C₂)ᶜ := by
    obtain ⟨x, hx⟩ := h₁.nonempty
    have hxC₂ : x ∉ C₂ := disjoint_left.1 hC₁C₂ hx
    have hcc : C₁ ⊆ connectedComponentIn C₂ᶜ x :=
      h₁.isConnected.isPreconnected.subset_connectedComponentIn hx
        (fun y hy => disjoint_left.1 hC₁C₂ hy)
    rcases h₂.connectedComponentIn_eq_filledHull_sdiff_or_compl hxC₂ with h | h
    · -- then `filledHull C₁ ⊆ filledHull C₂`, and `C₂` would lie in its own inside
      exfalso
      have hC₁ : C₁ ⊆ filledHull C₂ := hcc.trans (h ▸ sdiff_subset)
      have hfh : filledHull C₁ ⊆ filledHull C₂ := by
        simpa [filledHull_filledHull] using filledHull_mono (E := ℂ) hC₁
      have hint : filledHull C₁ \ C₁ ⊆ filledHull C₂ \ C₂ := by
        rw [← h₁.interior_filledHull, ← h₂.interior_filledHull]; exact interior_mono hfh
      obtain ⟨y, hy⟩ := h₂.nonempty
      exact (hint (hin hy)).2 hy
    · exact hcc.trans h.le
  intro y hy
  have hy1 : y ∈ filledHull C₁ := by
    have := filledHull_mono (E := ℂ) (hin.trans sdiff_subset) hy
    rwa [filledHull_filledHull] at this
  exact ⟨hy1, fun hyC => hsub hyC hy⟩

/-- **The ring region is open.** -/
theorem isOpen_ringRegion (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) :
    IsOpen (ringRegion C₁ C₂) := by
  unfold ringRegion
  rw [← h₁.interior_filledHull]
  exact isOpen_interior.sdiff (isCompact_filledHull_of_isJordanCurve h₂).isClosed

/-- **The ring region is connected.** -/
theorem isConnected_ringRegion (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) (hne : (ringRegion C₁ C₂).Nonempty) :
    IsConnected (ringRegion C₁ C₂) := by
  obtain ⟨a, ha⟩ := hne
  have hfh := filledHull_subset_inside h₁ h₂ hin
  have heq : ringRegion C₁ C₂ = connectedComponentIn (filledHull C₂ ∪ C₁)ᶜ a := by
    apply Subset.antisymm
    · intro b hb
      refine janiszewski (isCompact_filledHull_of_isJordanCurve h₂).isClosed h₁.isCompact.isClosed
        (isBounded_filledHull.2 h₂.isCompact.isBounded) h₁.isCompact.isBounded ?_ ?_ ?_
      · have : filledHull C₂ ∩ C₁ = ∅ :=
          eq_empty_of_forall_notMem fun x hx => (hfh hx.1).2 hx.2
        rw [this]; exact isPreconnected_empty
      · exact (isConnected_compl_filledHull rank_lt h₂.isCompact.isBounded).isPreconnected
          |>.subset_connectedComponentIn ha.2 subset_rfl hb.2
      · rw [← h₁.filledHull_sdiff_eq_connectedComponentIn ha.1]; exact hb.1
    · intro b hb
      have hbc : b ∈ connectedComponentIn C₁ᶜ a :=
        connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right) hb
      rw [← h₁.filledHull_sdiff_eq_connectedComponentIn ha.1] at hbc
      exact ⟨hbc, fun h => (connectedComponentIn_subset _ _ hb) (Or.inl h)⟩
  rw [heq]
  exact isConnected_connectedComponentIn_iff.2 (by
    rw [← heq] at *; exact fun h => h.elim (fun h' => ha.2 h') (fun h' => ha.1.2 h'))

/-- `∞` lies in the closure of the outside of a Jordan curve. -/
theorem infty_mem_closure_toExt_compl (h₁ : IsJordanCurve C₁) :
    (OnePoint.infty : OnePoint ℂ) ∈ closure (LiZhongQC.toExt (filledHull C₁)ᶜ) := by
  rw [mem_closure_iff_nhds]
  intro N hN
  rw [OnePoint.nhds_infty_eq, mem_sup, mem_map] at hN
  have hE : (filledHull C₁)ᶜ ∈ coclosedCompact ℂ :=
    (isCompact_filledHull_of_isJordanCurve h₁).compl_mem_coclosedCompact_of_isClosed
      (isCompact_filledHull_of_isJordanCurve h₁).isClosed
  obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem (inter_mem hN.1 hE)
  exact ⟨z, hz1, z, hz2, rfl⟩

/-- **The ring region is doubly connected** (Li–Zhong's `IsDoublyConnected`). -/
theorem isDoublyConnected_ringRegion (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) (hne : (ringRegion C₁ C₂).Nonempty) :
    LiZhongQC.IsDoublyConnected (ringRegion C₁ C₂) := by
  set Ω := ringRegion C₁ C₂ with hΩ
  set I := filledHull C₁ \ C₁ with hI
  have hfh := filledHull_subset_inside h₁ h₂ hin
  have hIo : IsOpen I := by rw [hI, ← h₁.interior_filledHull]; exact isOpen_interior
  set S₁ : Set (OnePoint ℂ) := LiZhongQC.toExt (filledHull C₂) with hS₁
  set S₂ : Set (OnePoint ℂ) := closure (LiZhongQC.toExt (filledHull C₁)ᶜ) with hS₂
  have hcoe : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.continuous_coe
  have hS₁c : IsClosed S₁ :=
    ((isCompact_filledHull_of_isJordanCurve h₂).image hcoe).isClosed
  have hS₂c : IsClosed S₂ := isClosed_closure
  have hS₁p : IsPreconnected S₁ := by
    have : IsPreconnected (filledHull C₂) := by
      rw [← h₂.closure_filledHull_sdiff]
      exact h₂.isConnected_filledHull_sdiff.isPreconnected.closure
    exact this.image _ hcoe.continuousOn
  have hS₂p : IsPreconnected S₂ :=
    ((isConnected_compl_filledHull rank_lt h₁.isCompact.isBounded).isPreconnected.image _
      hcoe.continuousOn).closure
  have hS₂I : S₂ ⊆ (LiZhongQC.toExt I)ᶜ := by
    refine closure_minimal ?_ (OnePoint.isOpen_image_coe.2 hIo).isClosed_compl
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [OnePoint.coe_eq_coe] at hwz
    exact hz (hwz ▸ hw.1)
  have hS₁I : S₁ ⊆ LiZhongQC.toExt I := image_mono hfh
  have hΩI : Ω ⊆ I := sdiff_subset
  -- the complement of `Ω` in `ℂ̂` is `S₁ ∪ S₂`
  have hcov : (LiZhongQC.toExt Ω)ᶜ = S₁ ∪ S₂ := by
    ext p
    constructor
    · intro hp
      induction p using OnePoint.rec with
      | infty => exact Or.inr (infty_mem_closure_toExt_compl h₁)
      | coe z =>
        by_cases hz2 : z ∈ filledHull C₂
        · exact Or.inl ⟨z, hz2, rfl⟩
        · right
          have hzI : z ∉ I := fun hzI => hp ⟨z, ⟨hzI, hz2⟩, rfl⟩
          have hzc : z ∈ closure (filledHull C₁)ᶜ := by
            rw [h₁.closure_compl_filledHull]; exact hzI
          exact image_closure_subset_closure_image hcoe ⟨z, hzc, rfl⟩
    · rintro (hp | hp) ⟨z, hz, rfl⟩
      · obtain ⟨w, hw, hwz⟩ := hp
        rw [OnePoint.coe_eq_coe] at hwz
        exact hz.2 (hwz ▸ hw)
      · exact hS₂I hp ⟨z, hΩI hz, rfl⟩
  have hdisj : Disjoint S₁ S₂ :=
    disjoint_left.2 fun p hp1 hp2 => hS₂I hp2 (hS₁I hp1)
  refine ⟨isOpen_ringRegion h₁ h₂, isConnected_ringRegion h₁ h₂ hin hne, ?_⟩
  -- transfer to the subtype
  set Z := (LiZhongQC.toExt Ω)ᶜ
  have hsub₁ : S₁ ⊆ Z := hcov ▸ subset_union_left
  have hsub₂ : S₂ ⊆ Z := hcov ▸ subset_union_right
  have hpre : ∀ {S : Set (OnePoint ℂ)}, S ⊆ Z → IsPreconnected S →
      IsPreconnected (((↑) : Z → OnePoint ℂ) ⁻¹' S) := fun {S} hS hSp => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hS]
    exact hSp
  obtain ⟨c, hc⟩ := h₂.nonempty
  refine natCard_connectedComponents_eq_two (K₁ := ((↑) : Z → OnePoint ℂ) ⁻¹' S₁)
    (K₂ := ((↑) : Z → OnePoint ℂ) ⁻¹' S₂) (hS₁c.preimage continuous_subtype_val)
    (hS₂c.preimage continuous_subtype_val) (hpre hsub₁ hS₁p) (hpre hsub₂ hS₂p)
    (x₁ := ⟨(c : OnePoint ℂ), hsub₁ ⟨c, subset_filledHull hc, rfl⟩⟩)
    (x₂ := ⟨OnePoint.infty, hsub₂ (infty_mem_closure_toExt_compl h₁)⟩)
    ⟨c, subset_filledHull hc, rfl⟩ (infty_mem_closure_toExt_compl h₁)
    (hdisj.preimage _) ?_
  ext p
  simp only [mem_union, mem_preimage, mem_univ, iff_true]
  have hp : (p : OnePoint ℂ) ∈ S₁ ∪ S₂ := hcov ▸ p.2
  exact hp

/-- **Conformal canonical form of the ring region** (Li–Zhong, Theorem 2.1): it is conformally a
punctured plane, a punctured disc or a round annulus. -/
theorem ringRegion_canonical_form (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) (hne : (ringRegion C₁ C₂).Nonempty) :
    LiZhongQC.ConformallyEquivalent (ringRegion C₁ C₂) LiZhongQC.puncturedPlane ∨
      LiZhongQC.ConformallyEquivalent (ringRegion C₁ C₂) LiZhongQC.puncturedDisc ∨
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
        LiZhongQC.ConformallyEquivalent (ringRegion C₁ C₂) (LiZhongQC.annulus r₁ r₂) :=
  LiZhongQC.thm2_1_canonical_form (isDoublyConnected_ringRegion h₁ h₂ hin hne)

end Thurston
