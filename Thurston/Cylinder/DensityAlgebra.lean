module

public import Thurston.Cylinder.FlowMap

@[expose] public section

/-! # Algebra of densities and the area of a sum (Stage 5.2, steps 3c and 5)

* `IsDensityFamily.add`, `IsDensityFamily.const_mul`, `isDensityFamily_tsum`: densities are closed
  under sums, constant multiples and countable sums.
* `sq_add_le_weighted`: `(a + b)² ≤ (1 + ε) a² + (1 + ε⁻¹) b²` in `[0, ∞]`.
* `densityArea_add_le`: `area(ρ + σ) ≤ (1 + ε) area ρ + (1 + ε⁻¹) area σ`. With `ε = a / √b` this
  gives the manuscript's `(√b + a)²` (Minkowski) for the cylinder density plus an auxiliary
  density of area `a²`.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem IsDensityFamily.add {ρ σ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    (hσ : IsDensityFamily σ) : IsDensityFamily (fun x z => ρ x z + σ x z) := by
  refine ⟨fun x => (hρ.1 x).add (hσ.1 x), fun x y => ?_⟩
  filter_upwards [hρ.2 x y, hσ.2 x y] with z h1 h2 hz hzy
  rw [h1 hz hzy, h2 hz hzy, add_mul]

theorem IsDensityFamily.const_mul {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (c : ℝ≥0∞) :
    IsDensityFamily (fun x z => c * ρ x z) := by
  refine ⟨fun x => (hρ.1 x).const_mul c, fun x y => ?_⟩
  filter_upwards [hρ.2 x y] with z h1 hz hzy
  rw [h1 hz hzy, mul_assoc]

theorem isDensityFamily_tsum {ρ : ℕ → Y → ℂ → ℝ≥0∞} (hρ : ∀ j, IsDensityFamily (ρ j)) :
    IsDensityFamily (fun x z => ∑' j, ρ j x z) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have e : (fun z => ∑' j, ρ j x z) = fun z => ⨆ n, ∑ j ∈ Finset.range n, ρ j x z :=
      funext fun z => ENNReal.tsum_eq_iSup_nat
    show Measurable (fun z => ∑' j, ρ j x z)
    rw [e]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun j _ => (hρ j).1 x
  · filter_upwards [ae_all_iff.2 fun j => (hρ j).2 x y] with z h hz hzy
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun j => h j hz hzy

/-- **Weighted square of a sum.** -/
theorem sq_add_le_weighted (a b : ℝ≥0∞) {ε : ℝ≥0∞} (h0 : ε ≠ 0) (ht : ε ≠ ⊤) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
  have hinv0 : ε⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · have : (1 + ε) * (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
    rw [this, top_add]; exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · have : (1 + ε⁻¹) * (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
    rw [this]; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift ε to ℝ≥0 using ht
  have hε : ε ≠ 0 := by exact_mod_cast h0
  rw [← ENNReal.coe_inv hε]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have hεr : (0 : ℝ) < ε := by positivity
  have key : 2 * (a : ℝ) * b ≤ ε * a ^ 2 + (ε : ℝ)⁻¹ * b ^ 2 := by
    have h := sq_nonneg ((ε : ℝ) * a - b)
    have : (ε : ℝ)⁻¹ * ((ε : ℝ) * a - b) ^ 2 = ε * a ^ 2 + (ε : ℝ)⁻¹ * b ^ 2 - 2 * a * b := by
      field_simp; ring
    nlinarith [mul_nonneg (inv_nonneg.2 hεr.le) h]
  nlinarith [key]

variable [IsManifold 𝓘(ℂ) ω Y]

/-- **The area of a sum of two densities.** -/
theorem densityArea_add_le {ρ σ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ)
    (hσ : IsDensityFamily σ) {ε : ℝ≥0∞} (h0 : ε ≠ 0) (ht : ε ≠ ⊤) :
    densityArea (fun x z => ρ x z + σ x z) ≤ (1 + ε) * densityArea ρ + (1 + ε⁻¹) * densityArea σ := by
  by_cases hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P
  · obtain ⟨x, P, hP⟩ := hP
    rw [densityArea_eq_tsum (hρ.add hσ) hP, densityArea_eq_tsum hρ hP, densityArea_eq_tsum hσ hP,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← lintegral_const_mul _ ((hρ.1 (x i)).pow_const 2),
      ← lintegral_const_mul _ ((hσ.1 (x i)).pow_const 2),
      ← lintegral_add_left (((hρ.1 (x i)).pow_const 2).const_mul _)]
    exact lintegral_mono fun z => sq_add_le_weighted _ _ h0 ht
  · have htop : ∀ τ : Y → ℂ → ℝ≥0∞, densityArea τ = ⊤ := fun τ => by
      unfold densityArea
      refine iInf_eq_top.2 fun x => iInf_eq_top.2 fun P => iInf_eq_top.2 fun h => ?_
      exact absurd ⟨x, P, h⟩ hP
    rw [htop ρ, ENNReal.mul_top (by simp), top_add]
    exact le_top

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **The supremum of countably many densities is a density.** The auxiliary densities of 3c are
combined by supremum: then `(sup)² ≤ ∑ squares`, and suprema of lower semicontinuous weights stay
lower semicontinuous. -/
theorem isDensityFamily_iSup {ι : Type*} [Countable ι] {ρ : ι → Y → ℂ → ℝ≥0∞} (hρ : ∀ j, IsDensityFamily (ρ j)) :
    IsDensityFamily (fun x z => ⨆ j, ρ j x z) := by
  refine ⟨fun x => Measurable.iSup fun j => (hρ j).1 x, fun x y => ?_⟩
  filter_upwards [ae_all_iff.2 fun j => (hρ j).2 x y] with z h hz hzy
  rw [ENNReal.iSup_mul]
  exact iSup_congr fun j => h j hz hzy

/-- `(⨆ aⱼ)² ≤ ∑ aⱼ²`. -/
theorem sq_iSup_le_tsum {ι : Type*} (a : ι → ℝ≥0∞) : (⨆ j, a j) ^ 2 ≤ ∑' j, a j ^ 2 := by
  rw [sq, ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  rcases le_total (a i) (a j) with h | h
  · calc a i * a j ≤ a j * a j := mul_le_mul_left h _
      _ = a j ^ 2 := (sq _).symm
      _ ≤ ∑' k, a k ^ 2 := le_tsum (fun k => a k ^ 2) j
  · calc a i * a j ≤ a i * a i := mul_le_mul_right h _
      _ = a i ^ 2 := (sq _).symm
      _ ≤ ∑' k, a k ^ 2 := le_tsum (fun k => a k ^ 2) i

/-- The area of a supremum over any countable family is at most the sum of the areas. -/
theorem densityArea_iSup_le_of_chartPartition {ι : Type*} [Countable ι]
    {ρ : ι → Y → ℂ → ℝ≥0∞} (hρ : ∀ j, IsDensityFamily (ρ j))
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    densityArea (fun x z => ⨆ j, ρ j x z) ≤ ∑' j, densityArea (ρ j) := by
  rw [densityArea_eq_tsum (isDensityFamily_iSup hρ) hP]
  simp_rw [densityArea_eq_tsum (hρ _) hP]
  rw [tsum_comm]
  refine tsum_le_tsum fun i => ?_
  rw [← lintegral_tsum fun j => (((hρ j).1 (x i)).pow_const 2).aemeasurable]
  exact lintegral_mono fun z => sq_iSup_le_tsum _

/-- **The area of a supremum of densities is at most the sum of the areas.** -/
theorem densityArea_iSup_le {ρ : ℕ → Y → ℂ → ℝ≥0∞} (hρ : ∀ j, IsDensityFamily (ρ j)) :
    densityArea (fun x z => ⨆ j, ρ j x z) ≤ ∑' j, densityArea (ρ j) := by
  by_cases hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P
  · obtain ⟨x, P, hP⟩ := hP
    exact densityArea_iSup_le_of_chartPartition hρ hP
  · have htop : ∀ τ : Y → ℂ → ℝ≥0∞, densityArea τ = ⊤ := fun τ => by
      unfold densityArea
      refine iInf_eq_top.2 fun x => iInf_eq_top.2 fun P => iInf_eq_top.2 fun h => ?_
      exact absurd ⟨x, P, h⟩ hP
    rw [htop _, ← htop (ρ 0)]
    exact le_tsum (fun j => densityArea (ρ j)) 0

/-- The area of a constant multiple. -/
theorem densityArea_const_mul_le {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (c : ℝ≥0∞)
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) :
    densityArea (fun x z => c * ρ x z) = c ^ 2 * densityArea ρ := by
  obtain ⟨x, P, hP⟩ := hP
  rw [densityArea_eq_tsum (hρ.const_mul c) hP, densityArea_eq_tsum hρ hP, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← lintegral_const_mul _ ((hρ.1 (x i)).pow_const 2)]
  exact lintegral_congr fun z => by rw [mul_pow]

end Thurston
