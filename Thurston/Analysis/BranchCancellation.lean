module

public import Thurston.Analysis.SubMeanHolo
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! # Cancellation and mass transport for a sum of inverse-branch contributions -/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace Thurston

/-- The real projection defect of an absolutely summable family splits into cancellation
and the angular defect of the sum, both nonnegative. -/
theorem branch_defect_split {ι : Type*} {a : ι → ℂ} (ha : Summable fun i => ‖a i‖) :
    let S := ∑' i, ‖a i‖
    let z := ∑' i, a i
    0 ≤ S - ‖z‖ ∧ 0 ≤ ‖z‖ - z.re ∧ S - z.re = (S - ‖z‖) + (‖z‖ - z.re) := by
  intro S z
  exact ⟨sub_nonneg.mpr (norm_tsum_le_tsum_norm ha),
    sub_nonneg.mpr (Complex.re_le_norm z), by ring⟩

/-- An individual branch can lose at most the total real projection defect in passing
to the summed differential on the same region. -/
theorem setIntegral_branch_norm_le_sum_norm_add_defect {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (a : ι → X → ℂ) (i : ι) (U : Set X)
    (ha : ∀ᵐ x ∂μ, Summable fun j => ‖a j x‖)
    (hi : Integrable (a i) μ)
    (hS : Integrable (fun x => ∑' j, ‖a j x‖) μ)
    (hz : Integrable (fun x => ∑' j, a j x) μ) :
    (∫ x in U, ‖a i x‖ ∂μ) ≤
      (∫ x in U, ‖∑' j, a j x‖ ∂μ) +
      (∫ x, (∑' j, ‖a j x‖) - (∑' j, a j x).re ∂μ) := by
  let S : X → ℝ := fun x => ∑' j, ‖a j x‖
  let z : X → ℂ := fun x => ∑' j, a j x
  let D : X → ℝ := fun x => S x - (z x).re
  have hD : Integrable D μ := hS.sub (Complex.reCLM.integrable_comp hz)
  have hDpos : ∀ᵐ x ∂μ, 0 ≤ D x := ha.mono fun x hx =>
    sub_nonneg.mpr ((Complex.re_le_norm (z x)).trans (norm_tsum_le_tsum_norm hx))
  have hle : ∀ᵐ x ∂μ, ‖a i x‖ ≤ ‖z x‖ + D x := by
    filter_upwards [ha] with x hx
    have hix : ‖a i x‖ ≤ S x := hx.le_tsum i (fun j _ => norm_nonneg (a j x))
    have hz' := Complex.re_le_norm (z x)
    dsimp [D]
    linarith
  have hu : (∫ x in U, ‖a i x‖ ∂μ) ≤ ∫ x in U, ‖z x‖ + D x ∂μ :=
    integral_mono_ae hi.norm.integrableOn (hz.norm.integrableOn.add hD.integrableOn)
      (ae_restrict_of_ae hle) (μ := μ.restrict U)
  rw [integral_add hz.norm.integrableOn hD.integrableOn] at hu
  exact hu.trans (add_le_add (le_refl _) (setIntegral_le_integral hD hDpos))

/-- Integrable holomorphic branch coefficients with summable absolute areas have a
holomorphic sum on the target disc, by the area sub-mean inequality on smaller discs. -/
theorem differentiableOn_tsum_of_summable_branch_areas {ι : Type*} {b : ι → ℂ → ℂ}
    {z₀ : ℂ} {R : ℝ} (hb : ∀ i, DifferentiableOn ℂ (b i) (ball z₀ R))
    (hi : ∀ i, IntegrableOn (fun z => ‖b i z‖) (ball z₀ R))
    (hs : Summable fun i => ∫ z in ball z₀ R, ‖b i z‖) :
    DifferentiableOn ℂ (fun z => ∑' i, b i z) (ball z₀ R) := by
  intro z hz
  let r := (R - dist z z₀) / 3
  have hr : 0 < r := by
    have hz' := mem_ball.mp hz
    dsimp [r]
    linarith
  have hsub (v : ℂ) (hv : v ∈ ball z r) : closedBall v r ⊆ ball z₀ R := by
    intro w hw
    have h := dist_triangle w v z
    have h' := dist_triangle w z z₀
    have hv' := mem_ball.mp hv
    have hw' := mem_closedBall.mp hw
    rw [mem_ball]
    dsimp [r] at hr hv' hw'
    linarith
  have hB : ball z r ⊆ ball z₀ R := by
    intro v hv
    exact hsub v hv (mem_closedBall_self hr.le)
  let C := (Real.pi * r ^ 2)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV (v : ℂ) : volume.real (ball v r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    exact mul_comm _ _
  have hbound (i : ι) (v : ℂ) (hv : v ∈ ball z r) :
      ‖b i v‖ ≤ C * ∫ w in ball z₀ R, ‖b i w‖ := by
    have hmean := norm_le_setAverage_norm_ball hr
      (fun w hw => (hb i).analyticOnNhd isOpen_ball w (hsub v hv hw))
    rw [setAverage_eq, smul_eq_mul, hV] at hmean
    refine hmean.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact setIntegral_mono_set (hi i) (Eventually.of_forall fun w => norm_nonneg (b i w))
      (Eventually.of_forall fun _ hw => hsub v hv (ball_subset_closedBall hw))
  have hsum : DifferentiableOn ℂ (fun z => ∑' i, b i z) (ball z r) :=
    Complex.differentiableOn_tsum_of_summable_norm (hs.mul_left C)
      (fun i => (hb i).mono hB) isOpen_ball hbound
  exact (hsum.differentiableAt (ball_mem_nhds z hr)).differentiableWithinAt

end Thurston
