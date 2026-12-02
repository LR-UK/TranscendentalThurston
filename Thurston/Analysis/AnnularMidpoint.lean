module

public import Thurston.Analysis.AdmissibleArea
public import Thurston.Analysis.ChartPartitionL2

@[expose] public section

/-! # Midpoints of annulus-admissible conformal densities -/

open Set Filter MeasureTheory Complex LiZhongQC
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The lower bound required for the length of almost every parallel circle. -/
def ConfAnnulus.AEParallelLengthAtLeast (D : ConfAnnulus Y)
    (ρ : Y → ℂ → ℝ≥0∞) (L : ℝ≥0∞) : Prop :=
  ∀ᵐ r ∂(volume.restrict (Ioo D.r₁ D.r₂)),
    L ≤ ENNReal.ofReal r *
      ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ D.e (Complex.polarCoord.symm (r, θ))

/-- Averaging two conformal densities preserves their chart laws. -/
theorem isDensityFamily_midpoint {ρ b : Y → ℂ → ℝ≥0∞}
    (hρ : IsDensityFamily ρ) (hb : IsDensityFamily b) :
    IsDensityFamily (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)) := by
  refine ⟨fun x => measurable_const.mul ((hρ.1 x).add (hb.1 x)), fun x y => ?_⟩
  filter_upwards [hρ.2 x y, hb.2 x y] with z h₁ h₂ hz hzy
  rw [h₁ hz hzy, h₂ hz hzy, ← add_mul, ← mul_assoc]

/-- The exact chart law also holds for the average. -/
theorem isExactDensityFamily_midpoint {ρ b : Y → ℂ → ℝ≥0∞}
    (hρ : IsExactDensityFamily ρ) (hb : IsExactDensityFamily b) :
    IsExactDensityFamily (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)) := by
  intro x y z hz hzy
  dsimp only
  rw [hρ x y z hz hzy, hb x y z hz hzy, ← add_mul, ← mul_assoc]

/-- The common almost-everywhere parallel-circle length bound is preserved by
the midpoint of two conformal densities. -/
theorem ConfAnnulus.AEParallelLengthAtLeast.midpoint (D : ConfAnnulus Y)
    {ρ b : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (hb : IsDensityFamily b)
    (hρe : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {L : ℝ≥0∞}
    (h₁ : D.AEParallelLengthAtLeast ρ L) (h₂ : D.AEParallelLengthAtLeast b L) :
    D.AEParallelLengthAtLeast (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)) L := by
  filter_upwards [h₁, h₂, ae_restrict_mem measurableSet_Ioo] with r hr₁ hr₂ hr
  let F (θ : ℝ) := Complex.polarCoord.symm (r, θ)
  have hF (θ : ℝ) : F θ ∈ D.dom := by
    change D.r₁ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < D.r₂
    rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos (D.pos.trans hr.1)]
    exact hr
  have hFm : Measurable F := by
    simp only [F, LiZhongQC.polarCoord_symm_eq_circleMap]
    fun_prop
  have hm : Measurable (fun θ => annulusCoeff ρ D.e (F θ)) := by
    have h := (measurable_indicator_annulusCoeff hρe hρ.1 hP (isOpen_annulus _ _)
      D.continuousOn_e).comp hFm
    have heq : (D.dom.indicator (annulusCoeff ρ D.e)) ∘ F =
        fun θ => annulusCoeff ρ D.e (F θ) :=
      funext fun θ => indicator_of_mem (hF θ) _
    change Measurable ((D.dom.indicator (annulusCoeff ρ D.e)) ∘ F) at h
    rwa [heq] at h
  have hpoint (θ : ℝ) :
      annulusCoeff (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)) D.e (F θ) =
        (2 : ℝ≥0∞)⁻¹ * (annulusCoeff ρ D.e (F θ) + annulusCoeff b D.e (F θ)) := by
    simp only [annulusCoeff, mul_assoc, add_mul]
  change L ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
    annulusCoeff (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)) D.e (F θ)
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm]
  rw [mul_left_comm, mul_add]
  calc
    L = (2 : ℝ≥0∞)⁻¹ * (L + L) := by
      rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    _ ≤ _ := by gcongr

end Thurston
