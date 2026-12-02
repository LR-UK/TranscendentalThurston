module

public import Thurston.Levy.AnnularCollarCapping

@[expose] public section

/-! # The old part of a capped surface after cutting along smaller circles -/

open Set Metric Function Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻" => Opens.mk (ball (0 : ℂ) 1) isOpen_ball

private theorem annular_inversion_norm {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖(a : ℂ) / z‖ = a / ‖z‖ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

/-- Inverting a point of the unit disc whose radius is at least
(a/r) gives a point in the annular overlap, at radius at most (r). -/
theorem exists_round_cap_overlap_of_radius_ge
    {a r c : ℝ} (ha : 0 < a) (har : a < r) (hrc : r < c)
    (w : 𝔻) (hw : a / r ≤ ‖(w : ℂ)‖) :
    ∃ z : ℂ, z ∈ annulus a c ∧ ‖z‖ ≤ r ∧ (w : ℂ) = (a : ℂ) / z := by
  have hr := ha.trans har
  have hw₀ : 0 < ‖(w : ℂ)‖ := (div_pos ha hr).trans_le hw
  have hw₁ := mem_ball_zero_iff.1 w.2
  let z := (a : ℂ) / (w : ℂ)
  have hz₀ : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') (norm_pos_iff.1 hw₀)
  have hzNorm : ‖z‖ = a / ‖(w : ℂ)‖ := annular_inversion_norm ha _
  have hzA : a < ‖z‖ := by
    rw [hzNorm, lt_div_iff₀ hw₀]
    simpa using mul_lt_mul_of_pos_left hw₁ ha
  have hzR : ‖z‖ ≤ r := by
    rw [hzNorm, div_le_iff₀ hw₀]
    simpa only [mul_comm] using (div_le_iff₀ hr).1 hw
  refine ⟨z, ⟨hzA, hzR.trans_lt hrc⟩, hzR, (eq_div_iff hz₀).2 ?_⟩
  change (w : ℂ) * ((a : ℂ) / (w : ℂ)) = (a : ℂ)
  field_simp [norm_pos_iff.1 hw₀]

variable {I X V Y : Type*} [TopologicalSpace X] {B : Set X}

/-- The complement of the open cap discs is inside the old open
surface. Its points come from the complementary region (B).
A point lost from (B) lies in one of the strips between the shifted
circle and the original boundary circle. -/
theorem old_region_after_round_cap_cut
    (C : I → AnnularCappingCollar B) {c r : I → ℝ}
    (hr₀ : ∀ i, (C i).low < r i) (hr₁ : ∀ i, r i < (C i).mid)
    (hc : ∀ i, (C i).mid < c i)
    (src : V → X) (core : V → Y) (cap : I → 𝔻 → Y)
    (hSrc : Injective src)
    (hOld : ∀ v : V, src v ∈ B ∨ ∃ i z, z ∈ annulus (C i).low (c i) ∧
      (C i).chart z = src v)
    (hCover : ∀ p : Y, p ∈ range core ∨ ∃ i, p ∈ range (cap i))
    (hGlue : ∀ i z, z ∈ annulus (C i).low (c i) →
      ∃ (v : V) (w : 𝔻), src v = (C i).chart z ∧
        (w : ℂ) = ((C i).low : ℂ) / z ∧ core v = cap i w)
    (hOverlap : ∀ i (v : V) (w : 𝔻), cap i w = core v →
      ∃ z ∈ annulus (C i).low (c i), (C i).chart z = src v ∧
        (w : ℂ) = ((C i).low : ℂ) / z)
    (hHigh : ∀ i, c i < (C i).high) :
    let R := (⋃ i, cap i '' {w : 𝔻 | ‖(w : ℂ)‖ < (C i).low / r i})ᶜ
    R ⊆ range core ∧
      (∀ v, core v ∈ R → src v ∈ B) ∧
      ∀ v, src v ∈ B → core v ∉ R →
        ∃ i z, z ∈ annulus (r i) (C i).mid ∧ (C i).chart z = src v := by
  let R := (⋃ i, cap i '' {w : 𝔻 | ‖(w : ℂ)‖ < (C i).low / r i})ᶜ
  have hr (i : I) : 0 < r i := (C i).low_pos.trans (hr₀ i)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hCover p with h | ⟨i, w, rfl⟩
    · exact h
    · have hw : (C i).low / r i ≤ ‖(w : ℂ)‖ :=
        le_of_not_gt fun h => hp (mem_iUnion.2 ⟨i, w, h, rfl⟩)
      obtain ⟨z, hz, -, he⟩ := exists_round_cap_overlap_of_radius_ge (C i).low_pos
        (hr₀ i) ((hr₁ i).trans (hc i)) w hw
      obtain ⟨v, u, -, hu, hv⟩ := hGlue i z hz
      exact ⟨v, hv.trans (congrArg (cap i) (Subtype.ext (hu.trans he.symm)))⟩
  · intro v hv
    rcases hOld v with h | ⟨i, z, hz, hEq⟩
    · exact h
    · by_contra hvB
      have hzR : r i < ‖z‖ := (hr₁ i).trans_le (le_of_not_gt fun h =>
        hvB (hEq ▸ (C i).inner ⟨hz.1, h⟩))
      obtain ⟨v', w, hV', hw, hv'⟩ := hGlue i z hz
      have he : v' = v := hSrc (hV'.trans hEq)
      have hW : ‖(w : ℂ)‖ < (C i).low / r i := by
        rw [hw, annular_inversion_norm (C i).low_pos]
        exact (div_lt_div_iff_of_pos_left (C i).low_pos ((hr i).trans hzR)
          (hr i)).2 hzR
      exact hv (mem_iUnion.2 ⟨i, w, hW, hv'.symm.trans (congrArg core he)⟩)
  · intro v hv hvR
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 (of_not_not hvR)
    obtain ⟨z, hz, hzEq, hwEq⟩ := hOverlap i v w he
    refine ⟨i, z, ⟨?_, ?_⟩, hzEq⟩
    · change ‖(w : ℂ)‖ < (C i).low / r i at hw
      rw [hwEq, annular_inversion_norm (C i).low_pos] at hw
      exact (div_lt_div_iff_of_pos_left (C i).low_pos
        ((C i).low_pos.trans hz.1) (hr i)).1 hw
    · exact lt_of_not_ge fun h =>
        (C i).outer z h (hz.2.trans (hHigh i)).le (hzEq ▸ hv)

end Thurston
