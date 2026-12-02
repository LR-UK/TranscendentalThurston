module

public import Thurston.Cylinder.CylinderArea

@[expose] public section

/-! # The cylinder density on `Y` (assembly step 5, ANSWER Q0007)

For a countable family of flat cylinder charts `D j` of the lifted differential `G^* q`, the cylinder density
`ρ_cyl = ⨆_j (1/ℓ_j) · 1_{F_j(strip)} |G^* q|^{1/2}` is an exact density family with area at most
`b = ∑_j w_j/ℓ_j`, and its coefficient on each cylinder is at least `1/ℓ_j` times the flat
density.

* `densityArea_iSup_fin_le`: the area of a finite supremum is at most the sum of the areas.
* `cylDensity`, `isDensityFamily_cylDensity`, `isExactDensityFamily_cylDensity`,
  `densityArea_cylDensity_le`, `le_cylDensity`.
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem isDensityFamily_zero : IsDensityFamily (fun (_ : Y) (_ : ℂ) => (0 : ℝ≥0∞)) :=
  ⟨fun _ => measurable_const, fun _ _ => ae_of_all _ fun _ _ _ => by simp⟩

theorem isDensityFamily_iSup_fin {n : ℕ} {σ : Fin n → Y → ℂ → ℝ≥0∞}
    (hσ : ∀ j, IsDensityFamily (σ j)) : IsDensityFamily (fun x z => ⨆ j, σ j x z) :=
  isDensityFamily_iSup hσ

/-- The area of a finite supremum is at most the sum of the areas. -/
theorem densityArea_iSup_fin_le {n : ℕ} {σ : Fin n → Y → ℂ → ℝ≥0∞}
    (hσ : ∀ j, IsDensityFamily (σ j))
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) :
    densityArea (fun x z => ⨆ j, σ j x z) ≤ ∑ j, densityArea (σ j) := by
  obtain ⟨x, P, hP⟩ := hP
  simpa only [tsum_fintype] using densityArea_iSup_le_of_chartPartition hσ hP

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The cylinder density of a family of flat cylinder charts of `q`. -/
def cylDensity {q : Y → ℂ → ℂ} {ι : Type*} (D : ι → FlatCylChart q) : Y → ℂ → ℝ≥0∞ :=
  fun y z => ⨆ j, ENNReal.ofReal (1 / (D j).ℓ) * flatDensity q ((D j).F '' flatStrip (D j).w) y z

omit [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω X] in
/-- On each cylinder the cylinder density dominates `1/ℓ_j` times the flat density. -/
theorem le_cylDensity {q : Y → ℂ → ℂ} {ι : Type*} (D : ι → FlatCylChart q) (j : ι) (y : Y)
    (z : ℂ) : ENNReal.ofReal (1 / (D j).ℓ) * flatDensity q ((D j).F '' flatStrip (D j).w) y z ≤
      cylDensity D y z :=
  le_iSup (fun j => ENNReal.ofReal (1 / (D j).ℓ) *
    flatDensity q ((D j).F '' flatStrip (D j).w) y z) j

/-- The cylinder density of the lifted differential is a density family. -/
theorem isDensityFamily_cylDensity {q₀ : X → ℂ → ℂ} (hq₀ : IsHolQuadDiff q₀) {G : Y → X} {ι : Type*} [Countable ι]
    (D : ι → FlatCylChart (liftQD q₀ G))
    (hG : ∀ j, ∀ p ∈ (D j).F '' flatStrip (D j).w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    IsDensityFamily (cylDensity D) :=
  isDensityFamily_iSup fun j =>
    (isDensityFamily_flatDensity_liftQD hq₀ (D j).isOpen_image (hG j)).const_mul _

/-- The cylinder density of the lifted differential is exact. -/
theorem isExactDensityFamily_cylDensity {q₀ : X → ℂ → ℂ} {G : Y → X} {ι : Type*}
    (D : ι → FlatCylChart (liftQD q₀ G))
    (hG : ∀ j, ∀ p ∈ (D j).F '' flatStrip (D j).w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    IsExactDensityFamily (cylDensity D) :=
  isExactDensityFamily_iSup fun j =>
    (isExactDensityFamily_flatDensity_liftQD (hG j)).const_mul _

/-- The area of the cylinder density is at most the sum of the moduli. -/
theorem densityArea_cylDensity_le_tsum {q₀ : X → ℂ → ℂ} (hq₀ : IsHolQuadDiff q₀)
    {G : Y → X} {ι : Type*} [Countable ι] (D : ι → FlatCylChart (liftQD q₀ G))
    (hG : ∀ j, ∀ p ∈ (D j).F '' flatStrip (D j).w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    densityArea (cylDensity D) ≤ ∑' j, ENNReal.ofReal ((D j).w / (D j).ℓ) :=
  (densityArea_iSup_le_of_chartPartition (fun j =>
      (isDensityFamily_flatDensity_liftQD hq₀ (D j).isOpen_image (hG j)).const_mul _) hP).trans
    (ENNReal.tsum_le_tsum fun j => FlatCylChart.densityArea_smul_le_liftQD hq₀ (D j) (hG j) hP)

/-- The area of the cylinder density for a finite family. -/
theorem densityArea_cylDensity_le {q₀ : X → ℂ → ℂ} (hq₀ : IsHolQuadDiff q₀) {G : Y → X} {n : ℕ}
    (D : Fin n → FlatCylChart (liftQD q₀ G))
    (hG : ∀ j, ∀ p ∈ (D j).F '' flatStrip (D j).w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) :
    densityArea (cylDensity D) ≤ ∑ j, ENNReal.ofReal ((D j).w / (D j).ℓ) := by
  simpa only [tsum_fintype] using densityArea_cylDensity_le_tsum hq₀ D hG hP

end Thurston
