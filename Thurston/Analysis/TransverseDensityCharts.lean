module

public import Thurston.Analysis.PulledTransverseDensity
public import Thurston.Cylinder.ExactDensity
public import Thurston.MS.LocalInverse
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # The pulled-back covector gives an exact conformal density -/

open Set Filter Function Complex Topology LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

/-- The chain rule with a locally biholomorphic source change holds for the
totalised real derivative, including at points of nondifferentiability. -/
theorem fderiv_comp_holomorphic_source {g τ : ℂ → ℂ} {z : ℂ}
    (hτ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w)
    (hi : ∃ U ∈ 𝓝 z, InjOn τ U) :
    fderiv ℝ (g ∘ τ) z =
      (fderiv ℝ g (τ z)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv τ z)) := by
  have hτd := hτ.self_of_nhds
  by_cases hd : DifferentiableAt ℝ g (τ z)
  · have hτr : HasFDerivAt τ (ContinuousLinearMap.mul ℝ ℂ (deriv τ z)) z :=
      (hτd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
    exact (hd.hasFDerivAt.comp z hτr).fderiv
  · obtain ⟨s, hs, hsτ, hτs⟩ := MS.exists_holomorphic_localInverse
      (hτ.mono fun _ h => mdifferentiableAt_iff_differentiableAt.2 h) hi
    have hs₀ := hsτ.self_of_nhds
    have hsd : DifferentiableAt ℝ s (τ z) :=
      (hs.self_of_nhds.differentiableAt).restrictScalars ℝ
    have hnd : ¬ DifferentiableAt ℝ (g ∘ τ) z := by
      intro he
      apply hd
      have he' : DifferentiableAt ℝ (g ∘ τ) (s (τ z)) := hs₀.symm ▸ he
      apply (he'.comp (τ z) hsd).congr_of_eventuallyEq
      filter_upwards [hτs] with w hw
      exact congrArg g hw.symm
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.zero_comp]

/-- Right composition with complex multiplication multiplies the real covector
norm by the absolute value of the complex scalar. -/
theorem norm_comp_complex_mul (ℓ : ℂ →L[ℝ] ℝ) (a : ℂ) :
    ‖ℓ.comp (ContinuousLinearMap.mul ℝ ℂ a)‖ = ‖ℓ‖ * ‖a‖ := by
  let b : ℂ := ⟨ℓ 1, -ℓ I⟩
  have hb : ℓ = transverseCovector b := by
    ext z
    have hz : z.re • (1 : ℂ) + z.im • I = z := by apply Complex.ext <;> simp
    conv_lhs => rw [← hz, map_add, map_smul, map_smul]
    rw [transverseCovector_apply, mul_re]
    simp [b, smul_eq_mul]
    ring
  have he : (transverseCovector b).comp (ContinuousLinearMap.mul ℝ ℂ a) =
      transverseCovector (b * a) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', transverseCovector_apply]
    rw [mul_assoc]
  rw [hb, he, norm_transverseCovector, norm_transverseCovector, norm_mul]

/-- The square root of the pulled-back squared covector norm is conformally
covariant in the source coordinate. -/
theorem sqrt_pulledTransverseDensitySq_comp_mul (q : ℂ) (D : ℂ →L[ℝ] ℂ) (c : ℂ) :
    Real.sqrt (pulledTransverseDensitySq q (D.comp (ContinuousLinearMap.mul ℝ ℂ c))) =
      Real.sqrt (pulledTransverseDensitySq q D) * ‖c‖ := by
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
  rw [pulledTransverseDensitySq_of_sq, pulledTransverseDensitySq_of_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ← ContinuousLinearMap.comp_assoc, norm_comp_complex_mul]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The pullback transverse covector density expressed in each source chart.
The preferred target chart is used at the image of the point of evaluation. -/
def transversePullbackDensity (q : Y → ℂ → ℂ) (h : X → Y) (x : X) : ℂ → ℝ≥0∞ :=
  (chartAt ℂ x).target.indicator fun z =>
    let y := h ((chartAt ℂ x).symm z)
    ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (chartAt ℂ y y))
      (fderiv ℝ (fun w => chartAt ℂ y (h ((chartAt ℂ x).symm w))) z)))

/-- Exact covariance of the pullback density on the overlaps of source charts. -/
theorem isExactDensityFamily_transversePullbackDensity (q : Y → ℂ → ℂ) (h : X → Y) :
    IsExactDensityFamily (transversePullbackDensity q h) := by
  intro x x' z hz hzx'
  let τ := chartTransition x' x
  let x₀ := (chartAt ℂ x).symm z
  let y := h x₀
  let U := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ x').source
  have hU : IsOpen U := (chartAt ℂ x).symm.isOpen_inter_preimage (chartAt ℂ x').open_source
  have hzU : z ∈ U := ⟨hz, hzx'⟩
  have hUn : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hzU
  have hτ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w := hUn.mono
    fun w hw => s23_transition_differentiableAt x' x hw.1 hw.2
  have hτi : InjOn τ U := by
    intro v hv w hw he
    exact (chartAt ℂ x).symm.injOn hv.1 hw.1 ((chartAt ℂ x').injOn hv.2 hw.2 he)
  let g := fun v => chartAt ℂ y (h ((chartAt ℂ x').symm v))
  have hs (w : ℂ) (hw : w ∈ U) :
      (chartAt ℂ x').symm (τ w) = (chartAt ℂ x).symm w :=
    (chartAt ℂ x').left_inv hw.2
  have he : (fun w => chartAt ℂ y (h ((chartAt ℂ x).symm w))) =ᶠ[𝓝 z] g ∘ τ := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact congrArg (fun a => chartAt ℂ y (h a)) (hs w hw).symm
  have hτz : chartTransition x' x z ∈ (chartAt ℂ x').target := (chartAt ℂ x').map_source hzx'
  unfold transversePullbackDensity
  simp only [indicator_of_mem hz, indicator_of_mem hτz]
  rw [hs z hzU]
  change ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (chartAt ℂ y y))
    (fderiv ℝ (fun w => chartAt ℂ y (h ((chartAt ℂ x).symm w))) z))) =
    ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (chartAt ℂ y y)) (fderiv ℝ g (τ z)))) *
      ‖deriv τ z‖ₑ
  rw [he.fderiv_eq, fderiv_comp_holomorphic_source hτ ⟨U, hU.mem_nhds hzU, hτi⟩,
    sqrt_pulledTransverseDensitySq_comp_mul, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]

end Thurston
