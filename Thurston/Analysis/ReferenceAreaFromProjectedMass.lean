module

public import Thurston.Analysis.ComponentAC

@[expose] public section

/-! # Reference flat area of a chart carrying projected mass -/

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Thurston

/-- A uniform positive lower bound on projected mass also gives a
uniform positive lower bound for the reference area of the moving sets. -/
theorem eventually_reference_area_pos_of_projected_mass
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν]
    (hAC : ν ≪ μ) (lam : ℝ → Measure X)
    (hUnif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ B : Set X, MeasurableSet B →
      lam s B ≤ ν B + ε)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) {a : ℝ} (ha : 0 < a)
    (hMass : ∀ᶠ n in atTop, ENNReal.ofReal a ≤ lam (t n) (B n)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ENNReal.ofReal b ≤ μ (B n) := by
  let ε := ENNReal.ofReal a / 2
  have hε : 0 < ε := ENNReal.half_pos (ENNReal.ofReal_pos.2 ha).ne'
  obtain ⟨s₀, hs₀⟩ := hUnif ε hε
  have hFin : (∫⁻ x, ν.rnDeriv μ x ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) Measure.lintegral_rnDeriv_le
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hFin hε.ne'
  let b := (min δ 1).toReal
  have hb : 0 < b := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  refine ⟨b, hb, ?_⟩
  filter_upwards [ht.eventually_ge_atTop s₀, hMass] with n hn hm
  by_contra! h
  have hlt : μ (B n) < δ := h.trans_le (ENNReal.ofReal_toReal_le.trans (min_le_left _ _))
  have hν : ν (B n) < ε := by
    have h := hsmall (B n) hlt
    rw [← Measure.withDensity_rnDeriv_eq ν μ hAC, withDensity_apply _ (hB n)]
    exact h
  have h₂ := hm.trans (hs₀ (t n) hn (B n) (hB n))
  have h₃ : ν (B n) + ε < ENNReal.ofReal a := by
    rw [← ENNReal.add_halves (ENNReal.ofReal a)]
    exact ENNReal.add_lt_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ENNReal.half_le_self) hν
  exact h₂.not_gt h₃

end Thurston