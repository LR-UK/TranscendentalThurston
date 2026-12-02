module

public import Thurston.Analysis.AnnularMidpoint

@[expose] public section

/-! # The two-time midpoint estimate in the chart-partition L² space -/

open Set MeasureTheory Filter LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Once the midpoint has no less area than the reference density, expanding
its square gives the quantitative midpoint estimate on the chart partition. -/
theorem integral_sq_sub_le_of_densityArea_midpoint
    {ρ b : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (hb : IsDensityFamily b)
    (hρf : ∀ x z, ρ x z ≠ ⊤) (hbf : ∀ x z, b x z ≠ ⊤)
    (hρa : densityArea ρ ≠ ⊤) (hba : densityArea b ≠ ⊤)
    (hmin : densityArea ρ ≤ densityArea (fun x z => (2 : ℝ≥0∞)⁻¹ * (ρ x z + b x z)))
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    let μ := chartPartitionMeasure x P
    let R := fun p : ℕ × ℂ => (ρ (x p.1) p.2).toReal
    let B := fun p : ℕ × ℂ => (b (x p.1) p.2).toReal
    ∫ p, (B p - R p) ^ 2 ∂μ ≤ 2 * ((∫ p, B p ^ 2 ∂μ) - ∫ p, R p ^ 2 ∂μ) := by
  intro μ R B
  let M (y : Y) (z : ℂ) := (2 : ℝ≥0∞)⁻¹ * (ρ y z + b y z)
  let V (p : ℕ × ℂ) := (M (x p.1) p.2).toReal
  have hM := isDensityFamily_midpoint hρ hb
  have hMf y z : M y z ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨hρf y z, hbf y z⟩)
  have hV p : V p = (R p + B p) / 2 := by
    dsimp [V, M, R, B]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add (hρf _ _) (hbf _ _)]
    norm_num <;> ring
  have hρm : Measurable (fun p : ℕ × ℂ => ρ (x p.1) p.2) :=
    measurable_from_prod_countable_right fun i => hρ.1 (x i)
  have hMa : densityArea M ≠ ⊤ := by
    rw [← lintegral_sq_chartPartitionMeasure_eq_densityArea hM hP]
    refine (lt_of_le_of_lt (lintegral_mono
      (g := fun p : ℕ × ℂ => ρ (x p.1) p.2 ^ 2 + b (x p.1) p.2 ^ 2) ?_) ?_).ne
    · intro p
      let y := x p.1
      let z := p.2
      change M y z ^ 2 ≤ ρ y z ^ 2 + b y z ^ 2
      have hr := ENNReal.pow_ne_top (n := 2) (hρf y z)
      have hb' := ENNReal.pow_ne_top (n := 2) (hbf y z)
      apply (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (hMf y z))
        (ENNReal.add_ne_top.2 ⟨hr, hb'⟩)).1
      rw [ENNReal.toReal_add hr hb', ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow]
      change V p ^ 2 ≤ R p ^ 2 + B p ^ 2
      rw [hV]
      nlinarith [sq_nonneg (R p - B p), sq_nonneg (R p + B p)]
    · rw [lintegral_add_left (hρm.pow_const 2),
        lintegral_sq_chartPartitionMeasure_eq_densityArea hρ hP,
        lintegral_sq_chartPartitionMeasure_eq_densityArea hb hP]
      exact (ENNReal.add_ne_top.2 ⟨hρa, hba⟩).lt_top
  obtain ⟨hri, hre⟩ := integral_sq_chartPartitionMeasure_eq_densityArea hρ hρf hρa hP
  obtain ⟨hbi, hbe⟩ := integral_sq_chartPartitionMeasure_eq_densityArea hb hbf hba hP
  obtain ⟨hvi, hve⟩ := integral_sq_chartPartitionMeasure_eq_densityArea hM hMf hMa hP
  have hmin' : (∫ p, R p ^ 2 ∂μ) ≤ ∫ p, V p ^ 2 ∂μ := by
    rw [hre, hve]
    exact ENNReal.toReal_mono hMa hmin
  have he p : (B p - R p) ^ 2 = 2 * B p ^ 2 + 2 * R p ^ 2 - 4 * V p ^ 2 := by
    rw [hV]
    ring
  calc
    ∫ p, (B p - R p) ^ 2 ∂μ =
        2 * (∫ p, B p ^ 2 ∂μ) + 2 * (∫ p, R p ^ 2 ∂μ) - 4 * (∫ p, V p ^ 2 ∂μ) := by
      simp_rw [he]
      have hbi' : Integrable (fun p => 2 * B p ^ 2) μ := hbi.const_mul 2
      have hri' : Integrable (fun p => 2 * R p ^ 2) μ := hri.const_mul 2
      have hvi' : Integrable (fun p => 4 * V p ^ 2) μ := hvi.const_mul 4
      have ha := integral_add hbi' hri'
      have hs := integral_sub (hbi'.add hri') hvi'
      simpa only [Pi.add_apply, integral_const_mul] using
        hs.trans (congrArg (fun u => u - ∫ p, (4 : ℝ) * V p ^ 2 ∂μ) ha)
    _ ≤ _ := by linarith

end Thurston
