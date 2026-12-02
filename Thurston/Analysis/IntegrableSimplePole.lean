module

public import LiZhongQC.Lemmas.SchottkyDirectD3a

@[expose] public section

/-! # Integrable holomorphic coefficients have at most a simple pole -/

open Set Filter Topology Metric MeasureTheory LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

/-- Finite absolute quadratic area on a punctured disc forces the quadratic
coefficient to have at most a simple pole at its centre. -/
theorem exists_simple_pole_of_integrable_coefficient {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R \ {0}))
    (hfin : (∫⁻ z in ball (0 : ℂ) R \ {0}, ENNReal.ofReal ‖f z‖) < ⊤) :
    ∃ (a : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R \ {0}, f z = a / z + g z := by
  apply s82dx_simple_pole hf
  let F := ball (0 : ℂ) R \ {0}
  let A (k : ℕ) := ball (0 : ℂ) (R / ((k : ℝ) + 1))
  have hAm k : MeasurableSet (A k) := measurableSet_ball
  have hAnti : Antitone A := by
    intro i j hij
    apply ball_subset_ball
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hempty : ∀ z ∈ F, ∃ k, z ∉ A k := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (norm_pos_iff.2 hz0) hR)
    refine ⟨k, fun hzA => ?_⟩
    change z ∈ ball (0 : ℂ) (R / ((k : ℝ) + 1)) at hzA
    rw [mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hzA
    rw [one_div, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hR] at hk
    linarith
  have htail := s82dx_tail (φ := f) (F := F) hfin hAm hAnti hempty
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.pi * ε / 4) :=
    ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htail).2 _ hη).exists
  let δ := R / ((k : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hδR : δ ≤ R := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨2 * δ / 3, by positivity, fun {w} hw0 hw => ?_⟩
  have hw0' : w ≠ 0 := hw0
  rw [dist_zero_right] at hw
  have hwδ : 3 / 2 * ‖w‖ < δ := by linarith
  have hsub : ball w (‖w‖ / 2) ⊆ F ∩ A k := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hzδ : ‖z‖ < δ := by
      have htri := norm_add_le (z - w) w
      rw [sub_add_cancel] at htri
      linarith
    have hz0 : z ≠ 0 := by
      intro he
      rw [he, zero_sub, norm_neg] at hz
      linarith [norm_nonneg w]
    exact ⟨⟨mem_ball_zero_iff.2 (hzδ.trans_le hδR), hz0⟩, mem_ball_zero_iff.2 hzδ⟩
  have hbnd := s82dx_decay_bound hf hw0' (hwδ.trans_le hδR) (lintegral_mono_set hsub)
  have hre : Real.pi * (‖w‖ / 2) ^ 2 * ‖f w‖ < Real.pi * ε / 4 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 (hbnd.trans_lt hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_pos]

end Thurston
