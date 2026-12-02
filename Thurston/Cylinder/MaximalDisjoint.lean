module

public import Thurston.Cylinder.MaximalCylinder
public import Thurston.Cylinder.NaturalStrip

@[expose] public section

/-! # Maximal cylinder images are equal or disjoint -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} {γ : ℝ → X} {ℓ : ℝ}

/-- On a surface without entire natural developments, two cylinders centred on the same
trajectory extend to the union of their transverse intervals. -/
theorem CenteredCylinder.exists_union (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt q F z) → False)
    (B C : CenteredCylinder q γ ℓ) :
    ∃ D : CenteredCylinder q γ ℓ, B.image ⊆ D.image ∧ C.image ⊆ D.image := by
  classical
  let a := max B.leftWidth C.leftWidth
  let b := max B.rightWidth C.rightWidth
  have ha : 0 < a := B.left_pos.trans_le (le_max_left _ _)
  have hb : 0 < b := B.right_pos.trans_le (le_max_left _ _)
  have hI (v : ℝ) : v ∈ Ioo (-a) b ↔ v ∈ B.interval ∨ v ∈ C.interval := by
    change -a < v ∧ v < b ↔
      (-B.leftWidth < v ∧ v < B.rightWidth) ∨ (-C.leftWidth < v ∧ v < C.rightWidth)
    have hl : -a < v ↔ -B.leftWidth < v ∨ -C.leftWidth < v := by
      dsimp [a]
      rcases le_total B.leftWidth C.leftWidth with h | h
      · rw [max_eq_right h]
        exact ⟨Or.inr, fun he => he.elim (fun ht => (neg_le_neg h).trans_lt ht) id⟩
      · rw [max_eq_left h]
        exact ⟨Or.inl, fun he => he.elim id (fun ht => (neg_le_neg h).trans_lt ht)⟩
    have hr : v < b ↔ v < B.rightWidth ∨ v < C.rightWidth := by simp [b]
    rw [hl, hr]
    constructor
    · intro h
      rcases le_total v 0 with hv | hv
      · have hB : v < B.rightWidth := hv.trans_lt B.right_pos
        have hC : v < C.rightWidth := hv.trans_lt C.right_pos
        exact h.1.imp (fun h => ⟨h, hB⟩) (fun h => ⟨h, hC⟩)
      · have hB : -B.leftWidth < v := (neg_lt_zero.mpr B.left_pos).trans_le hv
        have hC : -C.leftWidth < v := (neg_lt_zero.mpr C.left_pos).trans_le hv
        exact h.2.imp (fun h => ⟨hB, h⟩) (fun h => ⟨hC, h⟩)
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨Or.inl h₁, Or.inl h₂⟩
      · exact ⟨Or.inr h₁, Or.inr h₂⟩
  let F : ℂ → X := fun z => if z.im ∈ B.interval then B.F z else C.F z
  have hFB (z : ℂ) (hz : z.im ∈ B.interval) : F z = B.F z := if_pos hz
  have hFC (z : ℂ) (hz : z.im ∈ C.interval) : F z = C.F z := by
    by_cases h : z.im ∈ B.interval
    · exact (hFB z h).trans (B.eq_of_mem_overlap hq C h hz)
    · exact if_neg h
  have hnat (z : ℂ) (hz : z.im ∈ Ioo (-a) b) : s26v_a_IsNatAt q F z := by
    rcases (hI _).1 hz with h | h
    · refine s26v_a_natAt_congr (B.natural z h) ?_
      filter_upwards [Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with u hu
      exact (hFB u hu).symm
    · refine s26v_a_natAt_congr (C.natural z h) ?_
      filter_upwards [Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with u hu
      exact (hFC u hu).symm
  have hcentral (t : ℝ) : F t = γ t := by
    have h0 : (t : ℂ).im ∈ B.interval := by
      rw [Complex.ofReal_im]
      exact ⟨neg_lt_zero.mpr B.left_pos, B.right_pos⟩
    exact (hFB t h0).trans (B.central t)
  have hper : Function.Periodic F (ℓ : ℂ) := by
    intro z
    have he : (z + (ℓ : ℂ)).im = z.im := by simp
    by_cases h : z.im ∈ B.interval
    · rw [hFB _ (he.symm ▸ h), hFB _ h]
      exact B.periodic z
    · simp only [F, he, if_neg h]
      exact C.periodic z
  have hinj (z z' : ℂ) (hz : z.im ∈ Ioo (-a) b) (hz' : z'.im ∈ Ioo (-a) b)
      (he : F z = F z') : ∃ n : ℤ, z' = z + n * ℓ := by
    have hi := naturalStrip_im_eq_of_eq hq hno hnat hz hz' he
    rcases (hI _).1 hz with h | h
    · have h' := hi ▸ h
      exact B.injective_mod_period z z' h h' (by simpa only [hFB z h, hFB z' h'] using he)
    · have h' := hi ▸ h
      exact C.injective_mod_period z z' h h' (by simpa only [hFC z h, hFC z' h'] using he)
  refine ⟨⟨a, b, ha, hb, F, hnat, hcentral, hper, hinj⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, (hI _).2 (Or.inl hz), hFB z hz⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, (hI _).2 (Or.inr hz), hFC z hz⟩

/-- The strip image is independent of transport along equality of the named period. -/
theorem CenteredCylinder.image_cast_period {ℓ' : ℝ} (h : ℓ = ℓ') (B : CenteredCylinder q γ ℓ) :
    (h ▸ B : CenteredCylinder q γ ℓ').image = B.image := by
  subst ℓ'
  rfl

/-- Meeting parallel strips fit into a common embedded strip if the
surface admits no entire natural development. -/
theorem FlatCylChart.exists_union_of_nonempty_inter (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False) (B C : FlatCylChart q)
    (hinter : (B.F '' flatStrip B.w ∩ C.F '' flatStrip C.w).Nonempty) :
    ∃ D : FlatCylChart q, B.F '' flatStrip B.w ⊆ D.F '' flatStrip D.w ∧
      C.F '' flatStrip C.w ⊆ D.F '' flatStrip D.w := by
  obtain ⟨p, ⟨z, hz, hzp⟩, hp⟩ := hinter
  obtain ⟨c, hc, hct⟩ := isTraj_naturalStrip_line (fun z hz => B.natural_neg_at hz) hz
  have hc₀ : c 0 = p := by simpa [hc] using hzp
  obtain ⟨B₀, hB⟩ := B.exists_centered_on_trajectory hq hct ⟨z, hz, hzp.trans hc₀.symm⟩
  obtain ⟨C₀, hC⟩ := C.exists_centered_on_trajectory hq hct (hc₀.symm ▸ hp)
  have hℓ := B₀.period_eq C₀ B.hℓ C.hℓ
  let C₁ : CenteredCylinder (-q) c B.ℓ := hℓ.symm ▸ C₀
  have hC₁ : C₁.image = C.F '' flatStrip C.w :=
    (C₀.image_cast_period hℓ.symm).trans hC
  obtain ⟨D₀, hBD, hCD⟩ := B₀.exists_union (Submodule.neg_mem _ hq) hno C₁
  let D := D₀.toFlatCylChart hq B.hℓ
  have hD : D.F '' flatStrip D.w = D₀.image := D₀.toFlatCylChart_image_eq hq B.hℓ
  have hBsub : B.F '' flatStrip B.w ⊆ D.F '' flatStrip D.w := by rw [← hB, hD]; exact hBD
  have hCsub : C.F '' flatStrip C.w ⊆ D.F '' flatStrip D.w := by rw [← hC₁, hD]; exact hCD
  exact ⟨D, hBsub, hCsub⟩

/-- Two maximal cylinder images on a surface without entire natural developments
coincide whenever they meet. -/
theorem FlatCylChart.image_eq_of_nonempty_inter_of_maximal (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False) (B C : FlatCylChart q)
    (hmaxB : ∀ D : FlatCylChart q, B.F '' flatStrip B.w ⊆ D.F '' flatStrip D.w →
      D.F '' flatStrip D.w ⊆ B.F '' flatStrip B.w)
    (hmaxC : ∀ D : FlatCylChart q, C.F '' flatStrip C.w ⊆ D.F '' flatStrip D.w →
      D.F '' flatStrip D.w ⊆ C.F '' flatStrip C.w)
    (hinter : (B.F '' flatStrip B.w ∩ C.F '' flatStrip C.w).Nonempty) :
    B.F '' flatStrip B.w = C.F '' flatStrip C.w := by
  obtain ⟨D, hBsub, hCsub⟩ := B.exists_union_of_nonempty_inter hq hno C hinter
  exact Subset.antisymm (hBsub.trans (hmaxC D hCsub)) (hCsub.trans (hmaxB D hBsub))

/-- A cylinder intersecting a maximal parallel cylinder is contained
in it. -/
theorem FlatCylChart.image_subset_of_nonempty_inter_of_maximal (hq : IsHolQuadDiff q)
    (hno : ∀ F : ℂ → X, (∀ z, s26v_a_IsNatAt (-q) F z) → False) (B C : FlatCylChart q)
    (hmaxB : ∀ D : FlatCylChart q, B.F '' flatStrip B.w ⊆ D.F '' flatStrip D.w →
      D.F '' flatStrip D.w ⊆ B.F '' flatStrip B.w)
    (hinter : (B.F '' flatStrip B.w ∩ C.F '' flatStrip C.w).Nonempty) :
    C.F '' flatStrip C.w ⊆ B.F '' flatStrip B.w := by
  obtain ⟨D, hBsub, hCsub⟩ := B.exists_union_of_nonempty_inter hq hno C hinter
  exact hCsub.trans (hmaxB D hBsub)


end Thurston
