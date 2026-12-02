module

public import Thurston.Levy.ChartLimitsCovariance
public import Thurston.Levy.GlueChartLimits
public import Thurston.Levy.GlobalCompactChartArea

@[expose] public section

/-! # A common chart subsequence gives global finite-area limits -/

open Set Filter Metric Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section
namespace Thurston

/-- Once the coefficient limits have been taken on a common
subsequence, the convergent holomorphic transitions glue them.
It suffices to control areas on finitely many compact pieces at a time. -/
theorem exists_global_stable_quadDiff_of_coefficient_limits
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (a : ℕ → X) (W P : ℕ → Set X) (hW : ∀ i, IsOpen (W i))
    (hsub : ∀ i, W i ⊆ (chartAt ℂ (a i)).source)
    (hP : IsChartPartition X a P) (hPW : ∀ i, P i ⊆ W i)
    (F : ℕ → ℕ → ℂ → ℂ) (Q : ℕ → ℂ → ℂ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hF : ∀ n i, ContinuousOn (F n i) (chartAt ℂ (a i) '' W i))
    (hHol : ∀ i, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n i) (chartAt ℂ (a i) '' W i))
    (hQ : ∀ i, DifferentiableOn ℂ (Q i) (chartAt ℂ (a i) '' W i) ∧
      TendstoLocallyUniformlyOn (fun n => F n i) (Q i) atTop (chartAt ℂ (a i) '' W i) ∧
      (∫⁻ z in chartAt ℂ (a i) '' W i, ‖Q i z‖ₑ) ≤ C)
    (hTotal : ∀ (s : Finset ℕ) (K : ℕ → Set ℂ),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ chartAt ℂ (a i) '' P i) →
        ∀ᶠ n in atTop, (∑ i ∈ s, ∫⁻ z in K i, ‖F n i z‖ₑ) ≤ C)
    (hChange : ∀ i j x, x ∈ W i → x ∈ W j →
      let z := chartAt ℂ (a j) x
      let τ := chartTransition (a i) (a j)
      ∃ (D : Set ℂ) (τn : ℕ → ℂ → ℂ), IsOpen D ∧ z ∈ D ∧ D ⊆ chartAt ℂ (a j) '' W j ∧
        TendstoLocallyUniformlyOn τn τ atTop D ∧
        (∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) D) ∧
        ∀ᶠ n in atTop, F n j z = F n i (τn n z) * deriv (τn n) z ^ 2) :
    ∃ q : X → ℂ → ℂ, IsHolQuadDiff q ∧ quadDiffNorm q ≤ C ∧
      ∀ i, EqOn (q (a i)) (Q i) (chartAt ℂ (a i) '' W i) := by
  let U (i : ℕ) := chartAt ℂ (a i) '' W i
  have hU (i : ℕ) : IsOpen (U i) := (chartAt ℂ (a i)).isOpen_image_of_subset_source (hW i) (hsub i)
  have hcov (i j : ℕ) (x : X) (hxi : x ∈ W i) (hxj : x ∈ W j) :
      Q j (chartAt ℂ (a j) x) =
        Q i (chartAt ℂ (a i) x) * deriv (chartTransition (a i) (a j)) (chartAt ℂ (a j) x) ^ 2 := by
    let z := chartAt ℂ (a j) x
    let τ := chartTransition (a i) (a j)
    obtain ⟨D, τn, hD, hz, hDj, hτ, hτhol, hc⟩ := hChange i j x hxi hxj
    have hτx : τ z = chartAt ℂ (a i) x := by
      unfold τ z chartTransition
      rw [(chartAt ℂ (a j)).left_inv (hsub j hxj)]
    have hτz : τ z ∈ U i := hτx.symm ▸ mem_image_of_mem _ hxi
    have h := quadratic_coeff_limit_change_of_chart (hU i) hD (hQ i).2.1
      ((hQ j).2.1.mono hDj) hτ (hHol i) hτhol hz hτz hc
    change Q j z = Q i (τ z) * deriv τ z ^ 2 at h
    rw [hτx] at h
    exact h
  have hcover (x : X) : ∃ i, x ∈ W i := by
    have h : x ∈ ⋃ i, P i := hP.2.2.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i, hPW i hi⟩
  obtain ⟨q, hq, hEq⟩ := exists_holQuadDiff_of_compatible_chart_patches a W hW hsub hcover Q
    (fun i => (hQ i).1) hcov
  have hConv i : TendstoLocallyUniformlyOn (fun n => F n i) (q (a i)) atTop (U i) :=
    (hQ i).2.1.congr_right (hEq i).symm
  have hLoc i : (∫⁻ z in chartAt ℂ (a i) '' P i, ‖q (a i) z‖ₑ) ≠ ⊤ := by
    have he : (∫⁻ z in chartAt ℂ (a i) '' P i, ‖q (a i) z‖ₑ) =
        ∫⁻ z in chartAt ℂ (a i) '' P i, ‖Q i z‖ₑ :=
      setLIntegral_congr_fun (hP.1 i).2 fun z hz => by rw [hEq i (image_mono (hPW i) hz)]
    rw [he]
    exact (((lintegral_mono_set (image_mono (hPW i))).trans (hQ i).2.2).trans_lt hC.lt_top).ne
  refine ⟨q, hq, ?_, hEq⟩
  exact quadDiffNorm_le_of_eventual_compact_chart_area_bounds hq hP F
    (fun n i => (hF n i).mono (image_mono (hPW i)))
    (fun i z hz => (hConv i).tendsto_at (image_mono (hPW i) hz)) hLoc hTotal

end Thurston