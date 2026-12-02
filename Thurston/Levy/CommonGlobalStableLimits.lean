module

public import Thurston.Levy.ExhaustedChartLimits
public import Thurston.Levy.GlobalStableChartGluing

@[expose] public section

/-! # Global finite-area limits on every level of the covering tower -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section
namespace Thurston

/-- The chart exhaustions of all the levels share a single
subsequence. The limiting coefficients glue separately on each
level, with their total areas bounded by the moving differentials. -/
theorem exists_common_global_stable_quadDiffs
    {J : Type*} [Countable J] {X : J → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, ChartedSpace ℂ (X j)] [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (a : (j : J) → ℕ → X j) (W P : (j : J) → ℕ → Set (X j))
    (hW : ∀ j i, IsOpen (W j i)) (hsub : ∀ j i, W j i ⊆ (chartAt ℂ (a j i)).source)
    (hP : ∀ j, IsChartPartition (X j) (a j) (P j)) (hPW : ∀ j i, P j i ⊆ W j i)
    (F : ℕ → J → ℕ → ℂ → ℂ) (C : J → ℝ≥0∞) (hC : ∀ j, C j ≠ ⊤)
    (hF : ∀ n j i, ContinuousOn (F n j i) (chartAt ℂ (a j i) '' W j i))
    (hHol : ∀ j i, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n j i) (chartAt ℂ (a j i) '' W j i))
    (hBound : ∀ j i K, IsCompact K → K ⊆ chartAt ℂ (a j i) '' W j i →
      ∀ᶠ n in atTop, DifferentiableOn ℂ (F n j i) K ∧ (∫⁻ z in K, ‖F n j i z‖ₑ) ≤ C j)
    (hTotal : ∀ (j : J) (s : Finset ℕ) (K : ℕ → Set ℂ),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ chartAt ℂ (a j i) '' P j i) →
        ∀ᶠ n in atTop, (∑ i ∈ s, ∫⁻ z in K i, ‖F n j i z‖ₑ) ≤ C j)
    (hChange : ∀ j i l x, x ∈ W j i → x ∈ W j l →
      let z := chartAt ℂ (a j l) x
      let τ := chartTransition (a j i) (a j l)
      ∃ (D : Set ℂ) (τn : ℕ → ℂ → ℂ), IsOpen D ∧ z ∈ D ∧ D ⊆ chartAt ℂ (a j l) '' W j l ∧
        TendstoLocallyUniformlyOn τn τ atTop D ∧
        (∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) D) ∧
        ∀ᶠ n in atTop, F n j l z = F n j i (τn n z) * deriv (τn n) z ^ 2) :
    ∃ (σ : ℕ → ℕ) (q : (j : J) → X j → ℂ → ℂ), StrictMono σ ∧
      ∀ j, IsHolQuadDiff (q j) ∧ quadDiffNorm (q j) ≤ C j ∧
        ∀ i, TendstoLocallyUniformlyOn (fun n => F (σ n) j i) (q j (a j i)) atTop
          (chartAt ℂ (a j i) '' W j i) := by
  let U (p : J × ℕ) := chartAt ℂ (a p.1 p.2) '' W p.1 p.2
  have hU (p : J × ℕ) : IsOpen (U p) :=
    (chartAt ℂ (a p.1 p.2)).isOpen_image_of_subset_source (hW p.1 p.2) (hsub p.1 p.2)
  obtain ⟨σ, Q, hσ, hQ⟩ := exists_common_subseq_of_exhausted_chart_bounds U hU
    (fun n p => F n p.1 p.2) (fun p => C p.1) (fun p => hC p.1)
    (fun p => hBound p.1 p.2)
  have hGluing (j : J) : ∃ q : X j → ℂ → ℂ, IsHolQuadDiff q ∧ quadDiffNorm q ≤ C j ∧
      ∀ i, EqOn (q (a j i)) (Q (j, i)) (U (j, i)) := by
    apply exists_global_stable_quadDiff_of_coefficient_limits (a j) (W j) (P j)
      (hW j) (hsub j) (hP j) (hPW j) (fun n => F (σ n) j) (fun i => Q (j, i)) (hC j)
      (fun n i => hF (σ n) j i) (fun i => hσ.tendsto_atTop.eventually (hHol j i))
      (fun i => hQ (j, i)) (fun s K hK hD => hσ.tendsto_atTop.eventually (hTotal j s K hK hD))
    intro i l x hi hl
    obtain ⟨D, τn, hD, hz, hSub, hτ, hτhol, hEq⟩ := hChange j i l x hi hl
    refine ⟨D, fun n => τn (σ n), hD, hz, hSub, ?_,
      hσ.tendsto_atTop.eventually hτhol, hσ.tendsto_atTop.eventually hEq⟩
    intro u hu y hy
    obtain ⟨V, hV, hUnif⟩ := hτ u hu y hy
    exact ⟨V, hV, hσ.tendsto_atTop.eventually hUnif⟩
  choose q hq hNorm hEq using hGluing
  exact ⟨σ, q, hσ, fun j => ⟨hq j, hNorm j, fun i => (hQ (j, i)).2.1.congr_right (hEq j i).symm⟩⟩

end Thurston