module

public import Thurston.Analysis.PulledTransverseDensity
public import Thurston.Cylinder.TestingLoop
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Almost every annulus core is a transverse-length test -/

open Real Set Complex Filter MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The preferred-chart formula for the pulled-back transverse covector on an annulus. -/
def transverseAnnulusCoeff (q : Y → ℂ → ℂ) (F : ℂ → Y) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q (F z) (chartAt ℂ (F z) (F z)))
    (fderiv ℝ (fun w => chartAt ℂ (F z) (F w)) z)))

/-- Transverse length of an image testing circle, using the chart at the point being
differentiated. This expression is independent of the sign of the local square root. -/
def transverseLogCircleLength (q : Y → ℂ → ℂ) (F : ℂ → Y) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-π) π, let c := fun θ' : ℝ => exp ((s : ℂ) + (θ' : ℂ) * I)
    let y := F (c θ)
    ENNReal.ofReal (Real.sqrt (transverseAbsSq (q y (chartAt ℂ y y))
      (deriv (fun θ' : ℝ => chartAt ℂ y (F (c θ'))) θ)))

/-- The chain rule bounds the pointwise transverse speed on a logarithmic circle
by the covector operator norm times the Euclidean radius. -/
theorem transverse_circle_speed_le (q : Y → ℂ → ℂ) {F : ℂ → Y} {s θ : ℝ}
    (hd : DifferentiableAt ℝ (fun z' => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F z'))
      (exp ((s : ℂ) + (θ : ℂ) * I))) :
    let c := fun θ' : ℝ => exp ((s : ℂ) + (θ' : ℂ) * I)
    let y := F (c θ)
    ENNReal.ofReal (Real.sqrt (transverseAbsSq (q y (chartAt ℂ y y))
      (deriv (fun θ' : ℝ => chartAt ℂ y (F (c θ'))) θ))) ≤
      ENNReal.ofReal (Real.exp s) * transverseAnnulusCoeff q F (c θ) := by
  intro c y
  let z := c θ
  let g : ℂ → ℂ := fun w => chartAt ℂ y (F w)
  let D := fderiv ℝ g z
  have hcd : HasDerivAt c (z * I) θ := by
    have h := (((hasDerivAt_id θ).ofReal_comp).mul_const I).const_add (s : ℂ)
    simpa [c, z] using h.cexp
  have hcomp : HasDerivAt (g ∘ c) (D (z * I)) θ :=
    hd.hasFDerivAt.comp_hasDerivAt θ hcd
  have hzn : ‖z * I‖ = Real.exp s := by
    simp [z, c, Complex.norm_exp]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (q y (chartAt ℂ y y)) zero_lt_two
  unfold transverseAnnulusCoeff
  change ENNReal.ofReal (Real.sqrt (transverseAbsSq (q y (chartAt ℂ y y)) (deriv (g ∘ c) θ))) ≤
    ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq
      (q y (chartAt ℂ y y)) D))
  rw [hcomp.deriv, ← ha, transverseAbsSq_of_sq, pulledTransverseDensitySq_of_sq,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos s).le]
  apply ENNReal.ofReal_le_ofReal
  have h := ((transverseCovector a).comp D).le_opNorm (z * I)
  rw [hzn, mul_comm ‖(transverseCovector a).comp D‖ (Real.exp s)] at h
  simpa only [ContinuousLinearMap.comp_apply, Real.norm_eq_abs] using h

/-- A circle is locally absolutely continuous in surface coordinates. -/
def LocallyACCircle (F : ℂ → Y) (s : ℝ) : Prop :=
  ∀ θ₀ : ℝ, ∃ (x : Y) (a b : ℝ), a < θ₀ ∧ θ₀ < b ∧
    (∀ θ ∈ Icc a b, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
    AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I)))) a b

/-- Given the transverse-length calibration for a measured foliation,
the pulled-back covector coefficient passes its almost-every-circle length test. -/
theorem ConfAnnulus.ae_transverse_length_test (D : ConfAnnulus X)
    {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h) (q : Y → ℂ → ℂ)
    {L : ℝ≥0∞}
    (hcal : ∀ s ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
      LocallyACCircle (h ∘ D.e) s → L ≤ transverseLogCircleLength q (h ∘ D.e) s) :
    ∀ᵐ r ∂(volume.restrict (Ioo D.r₁ D.r₂)),
      L ≤ ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-π) π, transverseAnnulusCoeff q (h ∘ D.e) (Complex.polarCoord.symm (r, θ)) := by
  apply ae_polar_length_of_log _ D.pos D.lt
  filter_upwards [ae_testing_circle_locAC_and_diff hh D.pos D.lt D.inj D.holo,
    ae_restrict_mem measurableSet_Ioo] with s hs hsI
  refine (hcal s hsI hs.1).trans ?_
  unfold transverseLogCircleLength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((ae_restrict_of_ae hs.2).mono fun θ hθ => transverse_circle_speed_le q hθ)

end Thurston
