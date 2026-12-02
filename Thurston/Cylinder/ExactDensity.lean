module

public import Thurston.Cylinder.CircleSpeed
public import Thurston.Cylinder.NullDensity
public import Thurston.Cylinder.FlowDensity

@[expose] public section

/-! # Exactness of the auxiliary densities (ANSWER Q0004, step (d3))

The transformation law of each auxiliary density holds at every point (`IsExactDensityFamily`), so
its annulus coefficient is chart independent everywhere (`annulusCoeff_chart`).

* `isExactDensityFamily_flatDensity`: `1_W |q|^{1/2}` (law of `q`, `s26u_law`).
* `isExactDensityFamily_dyadicDensity`: `⨆_j 2^{-j} 1_{W_j} |q|^{1/2}`.
* `isExactDensityFamily_bgInd`, `isExactDensityFamily_nullDensity`: `1_U ds₀`, `⨆_j 2^j 1_{U_j} ds₀`.
* `isExactDensityFamily_flow`: the combined flow density `⨆_n c_n ρ_n`.
-/

open Set LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- `1_W |q|^{1/2}` is exact. -/
theorem isExactDensityFamily_flatDensity {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (W : Set Y) :
    IsExactDensityFamily (flatDensity q W) := by
  intro x y z hz hzy
  set τ := chartTransition y x with hτ
  have hτz : τ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (τ z) = (chartAt ℂ x).symm z := (chartAt ℂ y).left_inv hzy
  have hlaw := s26u_law hq x y hz hzy
  by_cases hzW : (chartAt ℂ x).symm z ∈ W
  · have h1 : z ∈ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} := ⟨hz, hzW⟩
    have h2 : τ z ∈ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
      ⟨hτz, by rw [hsymm]; exact hzW⟩
    simp only [flatDensity, indicator_of_mem h1, indicator_of_mem h2]
    rw [hlaw, norm_mul, norm_pow, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  · have h1 : z ∉ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} :=
      fun h => hzW h.2
    have h2 : τ z ∉ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
      fun h => hzW (by rw [← hsymm]; exact h.2)
    simp only [flatDensity, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The dyadic density is exact. -/
theorem isExactDensityFamily_dyadicDensity {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (W : ℕ → Set Y) : IsExactDensityFamily (dyadicDensity q W) :=
  isExactDensityFamily_iSup fun j =>
    (isExactDensityFamily_flatDensity hq (W j)).const_mul ((2 : ℝ≥0∞) ^ j)⁻¹

/-- `1_U ds₀` is exact. -/
theorem isExactDensityFamily_bgInd {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (U : Set Y) :
    IsExactDensityFamily (bgInd ψ U) := by
  intro x y z hz hzy
  have hτz : chartTransition y x z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (chartTransition y x z) = (chartAt ℂ x).symm z :=
    (chartAt ℂ y).left_inv hzy
  by_cases hU' : (chartAt ℂ x).symm z ∈ U
  · have h1 : z ∈ chartTrace x U := ⟨hz, hU'⟩
    have h2 : chartTransition y x z ∈ chartTrace y U := ⟨hτz, by rw [hsymm]; exact hU'⟩
    simp only [bgInd, indicator_of_mem h1, indicator_of_mem h2]
    exact isExactDensityFamily_bgDensity hψ x y z hz hzy
  · have h1 : z ∉ chartTrace x U := fun h => hU' h.2
    have h2 : chartTransition y x z ∉ chartTrace y U := fun h => hU' (by rw [← hsymm]; exact h.2)
    simp only [bgInd, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

/-- The null-set density is exact. -/
theorem isExactDensityFamily_nullDensity {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (U : ℕ → Set Y) :
    IsExactDensityFamily (nullDensity ψ U) :=
  isExactDensityFamily_iSup fun j => (isExactDensityFamily_bgInd hψ (U j)).const_mul _

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The combined flow density `⨆_n c_n ρ_n` is exact. -/
theorem isExactDensityFamily_flow {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (W : ℕ → ℕ → Set Y)
    (c : ℕ → ℝ≥0∞) :
    IsExactDensityFamily (fun y z => ⨆ n, c n * dyadicDensity q (W n) y z) :=
  isExactDensityFamily_iSup fun n => (isExactDensityFamily_dyadicDensity hq (W n)).const_mul _

end Thurston
