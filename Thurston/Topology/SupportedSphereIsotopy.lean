module

public import Thurston.Topology.OnePointIsotopy
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

@[expose] public section

/-! # Relative sphere isotopy for compactly supported plane maps -/

open Set Metric Topology TauCeti unitInterval

namespace Thurston

/-- A compactly supported plane homeomorphism fixing zero is isotopic
to the identity on the sphere relative to zero and infinity. -/
theorem isIsotopicToIdRel_onePointCongr_of_fixed_outside_ball
    (f : ℂ ≃ₜ ℂ) (hzero : f 0 = 0) {R : ℝ} (hR : 0 ≤ R)
    (hfixed : ∀ z, R ≤ ‖z‖ → f z = z) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) f.onePointCongr := by
  have hdisp (z : ℂ) : ‖f z - z‖ ≤ 2 * R := by
    by_cases hz : R ≤ ‖z‖
    · rw [hfixed z hz, sub_self, norm_zero]
      positivity
    · have hF : ‖f z‖ < R := by
        by_contra! H
        have e : f z = z := f.injective (hfixed (f z) H)
        rw [e] at H
        exact hz H
      exact (norm_sub_le (f z) z).trans (by linarith)
  let Φ := f.alexanderIsotopy (2 * R) hdisp
  have hΦ (t : I) (z : ℂ) (hz : z ∉ closedBall 0 R) : Φ.toContinuousMap (t, z) = z := by
    by_cases ht : t = 0
    · rw [ht, Φ.map_zero_left]
    have ht' : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
    have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 ht'.symm
    have hinv : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ hpos).2 t.2.2
    have hnorm : R ≤ ‖(t : ℝ)⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      have hz' : R ≤ ‖z‖ := (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.2 h))).le
      exact hz'.trans (le_mul_of_one_le_left (norm_nonneg z) hinv)
    rw [Homeomorph.alexanderIsotopy_apply_of_ne_zero f (2 * R) hdisp ht, hfixed _ hnorm,
      smul_smul, mul_inv_cancel₀ ht', one_smul]
  have hΦzero (t : I) : Φ.toContinuousMap (t, 0) = 0 := by
    by_cases ht : t = 0
    · rw [ht, Φ.map_zero_left]
    · rw [Homeomorph.alexanderIsotopy_apply_of_ne_zero f (2 * R) hdisp ht,
        smul_zero, hzero, smul_zero]
  obtain ⟨Ψ, hinfty, hcoe⟩ := exists_ambientIsotopy_onePoint_of_fixed_off_compact Φ
    (isCompact_closedBall (0 : ℂ) R) hΦ
  refine ⟨Ψ, ?_, ?_⟩
  · intro t z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hinfty t
    · obtain rfl := Set.mem_singleton_iff.1 hz
      rw [hcoe, hΦzero]
  · intro z
    induction z using OnePoint.rec with
    | infty => rw [Ψ.final_apply, hinfty]; rfl
    | coe z =>
      rw [Ψ.final_apply, hcoe, ← Φ.final_apply]
      change ((f.alexanderIsotopy (2 * R) hdisp).final z : OnePoint ℂ) = _
      rw [Homeomorph.alexanderIsotopy_final]
      rfl

end Thurston

