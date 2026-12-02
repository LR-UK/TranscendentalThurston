module

public import Thurston.Proof.IntervalFibreMultiplicity
public import Thurston.Proof.FlatVariationSubdivision
public import TauCeti.Topology.EMetricSpace.CurveLength
public import TauCeti.Analysis.Calculus.MetricVariation

@[expose] public section

open Set Filter MeasureTheory TauCeti
open scoped ContDiff ENNReal Interval

namespace Thurston

/-- The total variation of a continuously differentiable real
coordinate is the integral of its fibre multiplicity. -/
theorem lintegral_interval_fibre_encard_eq_variation {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    (∫⁻ y, ((Icc a b ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) =
      ENNReal.ofReal (∫ x in a..b, |deriv f x|) := by
  rw [← hausdorffMeasure_real, ← hf.continuousOn.eVariationOn_eq_lintegral_encard,
    eVariationOn_eq_lintegral_enorm_derivWithin hf, hausdorffMeasure_real,
    ← restrict_Ioo_eq_restrict_Icc]
  have hf' : ContinuousOn (fun x => |derivWithin f (Icc a b) x|) (Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).abs
  have hI' : IntervalIntegrable (fun x => |derivWithin f (Icc a b) x|) volume a b :=
    hf'.intervalIntegrable_of_Icc hab.le
  have hD : IntervalIntegrable (fun x => |deriv f x|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hI' ⊢
    apply (integrableOn_congr_fun ?_ measurableSet_Ioo).1 hI'
    intro x hx
    change |derivWithin f (Icc a b) x| = |deriv f x|
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  rw [intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hD)
      (Eventually.of_forall fun x => abs_nonneg (deriv f x))]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ‖derivWithin f (Icc a b) x‖ₑ = ENNReal.ofReal |deriv f x|
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← Real.norm_eq_abs, ofReal_norm]

/-- If almost every level in a band has at least a fixed number of
crossings, its width times that number is a lower bound for the sum
of transverse variations. -/
theorem ofReal_width_mul_le_sum_variations_of_fibre_count
    {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ → ℝ) (h₀ : ∀ i, a i < b i)
    (h₁ : ∀ i, ContDiffOn ℝ 1 (f i) (Icc (a i) (b i)))
    (u v : ℝ) (N : ℕ∞)
    (hCross : ∀ᵐ y ∂(volume.restrict (Ioo u v)),
      (N : ℝ≥0∞) ≤ ∑ i, ((Icc (a i) (b i) ∩ f i ⁻¹' {y}).encard : ℝ≥0∞)) :
    ENNReal.ofReal (v - u) * (N : ℝ≥0∞) ≤
      ∑ i, ENNReal.ofReal (∫ x in a i..b i, |deriv (f i) x|) := by
  have hMeas (i : ι) : Measurable (fun y =>
      ((Icc (a i) (b i) ∩ f i ⁻¹' {y}).encard : ℝ≥0∞)) :=
    (measurable_of_countable ENat.toENNReal).comp (measurable_interval_fibre_encard (h₁ i).continuousOn)
  calc
    _ = ∫⁻ _ in Ioo u v, (N : ℝ≥0∞) := by rw [lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, mul_comm]
    _ ≤ ∫⁻ y in Ioo u v, ∑ i, ((Icc (a i) (b i) ∩ f i ⁻¹' {y}).encard : ℝ≥0∞) :=
      lintegral_mono_ae hCross
    _ ≤ ∫⁻ y, ∑ i, ((Icc (a i) (b i) ∩ f i ⁻¹' {y}).encard : ℝ≥0∞) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_finsetSum' _ (fun i _ => (hMeas i).aemeasurable)]
      exact Finset.sum_congr rfl fun i _ => lintegral_interval_fibre_encard_eq_variation (h₀ i) (h₁ i)

end Thurston

