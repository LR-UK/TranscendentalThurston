module

public import Thurston.Modulus.CurveModulus
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # Round annular neighbourhoods of an entire circle -/

open Set Metric Complex Topology LiZhongQC

namespace Thurston

theorem range_complex_mul_circle {r : ℝ} (hr : 0 < r) :
    range (fun t : Circle => (r : ℂ) * (t : ℂ)) = sphere (0 : ℂ) r := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (by simp [abs_of_pos hr])
  · intro hz
    have hzr := mem_sphere_zero_iff_norm.1 hz
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    let t : Circle := ⟨z / (r : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hzr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne'])⟩
    exact ⟨t, by change (r : ℂ) * (z / (r : ℂ)) = z; field_simp⟩

/-- An open neighbourhood of a positive-radius circle contains a
round annulus with that circle in its interior. -/
theorem exists_round_annulus_subset_open_of_sphere_subset
    {V : Set ℂ} (ho : IsOpen V) {ρ : ℝ} (hρ : 0 < ρ)
    (hcore : sphere (0 : ℂ) ρ ⊆ V) :
    ∃ r R : ℝ, 0 < r ∧ r < ρ ∧ ρ < R ∧ annulus r R ⊆ V := by
  let F (p : ℝ × Circle) : ℂ := (p.1 : ℂ) * (p.2 : ℂ)
  have hF : Continuous F := (Complex.continuous_ofReal.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hFV : IsOpen (F ⁻¹' V) := ho.preimage hF
  have hsub : ({ρ} : Set ℝ) ×ˢ (univ : Set Circle) ⊆ F ⁻¹' V := by
    rintro ⟨t, z⟩ ⟨ht, -⟩
    obtain rfl := Set.mem_singleton_iff.1 ht
    exact hcore (mem_sphere_zero_iff_norm.2 (by simp [F, abs_of_pos hρ]))
  obtain ⟨U, W, hU, -, hρU, hW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hFV hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU ρ (hρU (mem_singleton ρ))
  let η := min ε (ρ / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hηρ : η ≤ ρ / 2 := min_le_right _ _
  refine ⟨ρ - η, ρ + η, by linarith, by linarith, by linarith, ?_⟩
  intro w hw
  have hnorm : 0 < ‖w‖ := lt_trans (by linarith) hw.1
  have hwU : ‖w‖ ∈ U := by
    apply hεU
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  let z : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm, div_self hnorm.ne'])⟩
  have h := hUW (show (‖w‖, z) ∈ U ×ˢ W from ⟨hwU, hW (mem_univ _)⟩)
  have hEq : F (‖w‖, z) = w := by
    change (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) = w
    field_simp [Complex.ofReal_ne_zero.2 hnorm.ne']
  exact hEq ▸ h

end Thurston

