module

public import Thurston.Topology.TwoAnnularEnds

@[expose] public section

/-! # Moving either radial end of a round annulus to its unit circle -/

open Set Metric Topology Function Complex LiZhongQC
noncomputable section

namespace Thurston

/-- The identity at the inner end, and inversion scaled by the outer
radius at the outer end. -/
def roundAnnulusEndChart (R : ℝ) (inner : Bool) (z : ℂ) : ℂ :=
  if inner then z else (R : ℂ) / z

theorem roundAnnulusEndChart_involutive {R : ℝ} (hR : 0 < R) (i : Bool) :
    Involutive (roundAnnulusEndChart R i) := by
  intro z
  cases i
  · have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    simp only [roundAnnulusEndChart, Bool.false_eq_true, ite_false]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
  · rfl

theorem roundAnnulusEndChart_differentiableAt (R : ℝ) (i : Bool) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (roundAnnulusEndChart R i) z := by
  cases i
  · exact (differentiableAt_const (R : ℂ)).div differentiableAt_id hz
  · exact differentiableAt_id

theorem roundAnnulusEndChart_mapsTo {R : ℝ} (hR : 1 < R) (i : Bool) :
    MapsTo (roundAnnulusEndChart R i) (annulus 1 R) (annulus 1 R) := by
  intro z hz
  cases i
  · change 1 < ‖(R : ℂ) / z‖ ∧ ‖(R : ℂ) / z‖ < R
    have hp := zero_lt_one.trans hz.1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hR).le]
    exact ⟨(lt_div_iff₀ hp).2 (by simpa using hz.2), (div_lt_iff₀ hp).2 (by
      simpa using mul_lt_mul_of_pos_left hz.1 (zero_lt_one.trans hR))⟩
  · exact hz

theorem roundAnnulusEndChart_mapsTo_sphere {R : ℝ} (hR : 0 < R) (i : Bool) :
    MapsTo (roundAnnulusEndChart R i) (sphere 0 1) (sphere 0 (if i then (1 : ℝ) else R)) := by
  intro z hz
  cases i
  · change (R : ℂ) / z ∈ sphere (0 : ℂ) R
    rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.1 hz, div_one,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
  · exact hz

theorem roundAnnulusEndChart_image_sphere {R : ℝ} (hR : 0 < R) (i : Bool) :
    roundAnnulusEndChart R i '' sphere 0 1 = sphere 0 (if i then (1 : ℝ) else R) := by
  apply Subset.antisymm (image_subset_iff.2 (roundAnnulusEndChart_mapsTo_sphere hR i))
  intro z hz
  refine ⟨roundAnnulusEndChart R i z, ?_, roundAnnulusEndChart_involutive hR i z⟩
  cases i
  · change (R : ℂ) / z ∈ sphere (0 : ℂ) 1
    change z ∈ sphere (0 : ℂ) R at hz
    rw [mem_sphere_zero_iff_norm, norm_div, mem_sphere_zero_iff_norm.1 hz,
      Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
  · exact hz

/-- For any outward neighbourhood of the unit circle, all points close
enough to the designated end move into that neighbourhood. -/
theorem exists_roundAnnulusEndChart_mapsTo_unit_end {R : ℝ} (hR : 1 < R) (i : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, MapsTo (roundAnnulusEndChart R i)
      (roundAnnulusEnd 1 R i δ) (roundAnnulusEnd 1 R true ε) := by
  cases i
  · have hR₀ := zero_lt_one.trans hR
    have hp : 0 < 1 + ε := by linarith
    have hd : 0 < R - R / (1 + ε) := by
      rw [sub_pos, div_lt_iff₀ hp]
      nlinarith
    refine ⟨_, hd, fun z hz => ⟨roundAnnulusEndChart_mapsTo hR false hz.1, ?_⟩⟩
    change ‖(R : ℂ) / z‖ < 1 + ε
    have hnorm : R - (R - R / (1 + ε)) < ‖z‖ := hz.2
    rw [sub_sub_cancel] at hnorm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le, div_lt_iff₀ (zero_lt_one.trans hz.1.1)]
    simpa only [mul_comm] using (div_lt_iff₀ hp).1 hnorm
  · exact ⟨ε, hε, fun _ hz => hz⟩

/-- The same coordinate read backwards brings a sufficiently small
outward unit collar into any prescribed radial end neighbourhood. -/
theorem exists_roundAnnulusEndChart_mapsTo_end {R : ℝ} (hR : 1 < R) (i : Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, MapsTo (roundAnnulusEndChart R i)
      (roundAnnulusEnd 1 R true ε) (roundAnnulusEnd 1 R i δ) := by
  cases i
  · let d := min δ (R / 2)
    have hR₀ := zero_lt_one.trans hR
    have hd : 0 < d := lt_min hδ (half_pos hR₀)
    have hD : 0 < R - d := by have := min_le_right δ (R / 2); dsimp [d]; linarith
    have hp : 0 < R / (R - d) - 1 := by
      rw [sub_pos, lt_div_iff₀ hD]; linarith
    refine ⟨_, hp, fun z hz => ⟨roundAnnulusEndChart_mapsTo hR false hz.1, ?_⟩⟩
    change R - δ < ‖(R : ℂ) / z‖
    have hnorm : ‖z‖ < 1 + (R / (R - d) - 1) := hz.2
    have hn : ‖z‖ < R / (R - d) := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le]
    apply ((sub_le_sub_left (min_le_left δ (R / 2)) R)).trans_lt
    rw [lt_div_iff₀ (zero_lt_one.trans hz.1.1)]
    simpa only [mul_comm] using (lt_div_iff₀ hD).1 hn
  · exact ⟨δ, hδ, fun _ hz => hz⟩

end Thurston
