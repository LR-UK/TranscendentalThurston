module

public import Thurston.Proof.ChallengeAnalyticToGeometric
public import Thurston.Analysis.GenPartialsConverse
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace TranscendentalThurston

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]

/-- The challenge's analytic definition of a quasiconformal
homeomorphism agrees with the native geometric definition. -/
theorem analyticallyQuasiregularOn_iff_isQuasiconformal (f : S ≃ₜ T) :
    AnalyticallyQuasiregularOn univ f ↔ Thurston.IsQuasiconformal f := by
  refine ⟨?_, analyticallyQuasiregularOn_of_isQuasiconformal⟩
  rintro ⟨k, ⟨hk₀, hk₁⟩, hk⟩
  refine ⟨_, isKQuasiconformal_of_hasBeltramiBound ?_ hk₀ hk₁ hk⟩
  intro U g D hWeak hContinuous hSquare
  apply Thurston.hasGenPartials_of_hasWeakFDerivOn U.isOpen (by norm_num) (by norm_num) hContinuous hWeak
  intro K hKU hCompact
  have hMem : MemLp D 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm
      (hWeak.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume hKU))).2
      (hSquare.integrableOn_compact_subset hKU hCompact)
  exact ⟨(ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp_memLp' hMem,
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).comp_memLp' hMem⟩
end TranscendentalThurston

