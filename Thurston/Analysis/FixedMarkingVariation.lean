module

public import Thurston.Analysis.IntrinsicTwoTimeVariation

@[expose] public section

/-! # Transporting the two-time area comparison to the fixed markings -/

open Set Function MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- A regional comparison using the relative marking becomes the same
uniform comparison in the original reference marking. -/
theorem fixed_marking_area_comparison_of_relative
    {X₀ Xs Xt : Type*} [TopologicalSpace X₀] [TopologicalSpace Xs] [TopologicalSpace Xt]
    [MeasurableSpace X₀] [MeasurableSpace Xs] [MeasurableSpace Xt]
    [BorelSpace X₀] [BorelSpace Xs] [BorelSpace Xt]
    (ψs : X₀ ≃ₜ Xs) (ψt : X₀ ≃ₜ Xt)
    (μs : Measure Xs) (μt : Measure Xt) (cs ct ε : ℝ≥0∞)
    (hcompare : ∀ W, MeasurableSet W →
      (ct • Measure.map (ψs.symm.trans ψt).symm μt) W ≤ (cs • μs) W + ε ∧
      (cs • μs) W ≤ (ct • Measure.map (ψs.symm.trans ψt).symm μt) W + ε) :
    ∀ W, MeasurableSet W →
      (ct • Measure.map ψt.symm μt) W ≤ (cs • Measure.map ψs.symm μs) W + ε ∧
      (cs • Measure.map ψs.symm μs) W ≤ (ct • Measure.map ψt.symm μt) W + ε := by
  intro W hW
  let H := ψs.symm.trans ψt
  let U := ψs.symm ⁻¹' W
  have hU : MeasurableSet U := ψs.symm.continuous.measurable hW
  have he : H.symm ⁻¹' U = ψt.symm ⁻¹' W := by
    ext z
    change ψs.symm (ψs (ψt.symm z)) ∈ W ↔ ψt.symm z ∈ W
    rw [Homeomorph.symm_apply_apply]
  have h : (ct • Measure.map H.symm μt) U ≤ (cs • μs) U + ε ∧
      (cs • μs) U ≤ (ct • Measure.map H.symm μt) U + ε := hcompare U hU
  simp only [Measure.smul_apply] at h
  rw [Measure.map_apply H.symm.continuous.measurable hU] at h
  rw [he] at h
  simp only [Measure.smul_apply, Measure.map_apply ψs.symm.continuous.measurable hW,
    Measure.map_apply ψt.symm.continuous.measurable hW]
  exact h

/-- The regular-domain restriction and pushforward to the fixed target both
preserve the uniform regional error bound. -/
theorem measureMap_restrict_area_comparison {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ε : ℝ≥0∞}
    (hcompare : ∀ U, MeasurableSet U → μ U ≤ ν U + ε ∧ ν U ≤ μ U + ε)
    {V : Set X} (hV : MeasurableSet V) {G : X → Y} (hG : Measurable G) :
    ∀ W, MeasurableSet W →
      (Measure.map G (μ.restrict V)) W ≤ (Measure.map G (ν.restrict V)) W + ε ∧
      (Measure.map G (ν.restrict V)) W ≤ (Measure.map G (μ.restrict V)) W + ε := by
  intro W hW
  simp only [Measure.map_apply hG hW, Measure.restrict_apply (hG hW)]
  exact hcompare _ ((hG hW).inter hV)

end Thurston
