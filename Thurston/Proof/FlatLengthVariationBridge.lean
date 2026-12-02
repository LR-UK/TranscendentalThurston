module
public import Thurston.Proof.FlatIntervalSubdivision
public import Thurston.Proof.FlatChartVariationEstimate

@[expose] public section

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The intrinsic length of a path in a chart is bounded by the two
variations measured in that chart on the same interval. -/
theorem phiLengthOn_le_flat_variations
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b) {s t : ℝ} (hst : s ≤ t)
    (d : OpenPartialHomeomorph X ℂ) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qD : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ d.target → d.symm z ∈ (chartAt ℂ y).source →
      qD z = q y (chartAt ℂ y (d.symm z)) * deriv (chartAt ℂ y ∘ d.symm) z ^ 2)
    (p root : ℝ → ℂ) (hSrc : MapsTo γ.extend (Icc s t) d.source)
    (hExpr : EqOn p (d ∘ γ.extend) (Icc s t))
    (hRoot : ∀ u ∈ Ioo s t, root u ^ 2 = qD (p u))
    (hRe : IntervalIntegrable (fun u => |(root u * deriv p u).re|) volume s t)
    (hIm : IntervalIntegrable (fun u => |(root u * deriv p u).im|) volume s t)
    (hLoc : ∀ x ∈ Icc s t, ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 x ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t)) :
    phiLengthOn q γ s t ≤
      ENNReal.ofReal ((∫ u in s..t, |(root u * deriv p u).re|) +
        (∫ u in s..t, |(root u * deriv p u).im|)) := by
  obtain ⟨n, τ, y, hs, ht, hτ, hpart⟩ := exists_chart_subdivision_on_interval γ hst hLoc
  have hD : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  rw [phiLengthOn_eq_chart_lintegral_of_partition γ d hD qD hcov hSrc n τ y hs ht hτ hpart]
  refine (le_of_eq ?_).trans (chart_lintegral_le_flat_variations qD p root hst hRoot hRe hIm)
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hEq : p =ᶠ[𝓝 u] fun v => d (γ.extend v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hExpr ⟨hv.1.le, hv.2.le⟩
  change phiDensity qD (d (γ.extend u)) * ‖deriv (fun v => d (γ.extend v)) u‖ₑ =
    phiDensity qD (p u) * ‖deriv p u‖ₑ
  rw [← hEq.eq_of_nhds, ← hEq.deriv_eq]

end Thurston

