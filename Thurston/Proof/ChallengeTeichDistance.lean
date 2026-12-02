module

public import Thurston.Proof.ChallengeModulusAdapter
public import Thurston.Proof.ChallengeQCEquivalence
public import Thurston.Teichmuller.TeichDist

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TranscendentalThurston

private theorem geometricBound {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {f : X ≃ₜ Y} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk₁ : k < 1) (hf : HasBeltramiBound univ f k) :
    Thurston.IsKQuasiconformal ((1 + k) / (1 - k)) f := by
  refine isKQuasiconformal_of_hasBeltramiBound ?_ hk₀ hk₁ hf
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

/-- The analytic and geometric versions take the same infimum of
half-logarithms of dilatations in the marking class. -/
theorem teichDistance_eq_native {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] (A : Set S) (m n : Thurston.MarkedStructure S) :
    teichDistance surfacePredicates A (publicMarkedStructure m) (publicMarkedStructure n) =
      ENNReal.ofReal (Thurston.MarkedStructure.teichDist A m n) := by
  open Thurston.MarkedStructure in
  let D := dilSet A m n
  let cost (K : ℝ) := ENNReal.ofReal (Real.log K / 2)
  have hSet : {d | ∃ (k : ℝ) (_ : k ∈ Ico (0 : ℝ) 1)
      (h : m.carrier ≃ₜ n.carrier), HasBeltramiBound univ h k ∧
      Thurston.IsotopicToIdRel A ((m.marking.trans h).trans n.marking.symm) ∧
      d = cost ((1 + k) / (1 - k))} = cost '' D := by
    ext d
    constructor
    · rintro ⟨k, hk, f, hf, hIso, rfl⟩
      exact ⟨_, ⟨f, geometricBound hk.1 hk.2 hf, hIso⟩, rfl⟩
    · rintro ⟨K, ⟨f, hf, hIso⟩, rfl⟩
      have hPos : 0 < K + 1 := by linarith [hf.1]
      let k := (K - 1) / (K + 1)
      have hk₀ : 0 ≤ k := div_nonneg (sub_nonneg.mpr hf.1) hPos.le
      have hk₁ : k < 1 := (div_lt_one hPos).2 (by linarith)
      have hK : (1 + k) / (1 - k) = K := by
        apply (div_eq_iff (sub_ne_zero.mpr hk₁.ne')).2
        dsimp [k]
        field_simp [hPos.ne']
        ring
      exact ⟨k, ⟨hk₀, hk₁⟩, f, hasBeltramiBound_of_isKQuasiconformal hf, hIso,
        congrArg cost hK.symm⟩
  change sInf _ = cost (Thurston.MarkedStructure.extDil A m n)
  refine (congrArg sInf hSet).trans ?_
  open Thurston.MarkedStructure in
  let K₀ := extDil A m n
  have hK₀ : 0 < K₀ :=
    (zero_lt_one : (0 : ℝ) < 1).trans_le (Thurston.MarkedStructure.one_le_extDil (A := A) m n)
  apply le_antisymm
  · haveI : NeBot (𝓝[D] K₀) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (csInf_mem_closure (Thurston.MarkedStructure.dilSet_nonempty m n)
          (Thurston.MarkedStructure.dilSet_bddBelow m n))
    have hc : ContinuousAt cost K₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log hK₀.ne').div_const 2)
    exact ge_of_tendsto hc.continuousWithinAt (mem_of_superset self_mem_nhdsWithin
      fun K hK => sInf_le (mem_image_of_mem cost hK))
  · apply le_sInf
    rintro _ ⟨K, hK, rfl⟩
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.log_le_log hK₀ (Thurston.MarkedStructure.extDil_le hK)) (by norm_num))

end TranscendentalThurston


