module

public import Thurston.Foliation.DenseSimpleCoordinates
public import Thurston.Modulus.WeightedCurveFiniteness
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
  {o : TeichM S A hg hex}

/-- The norm has a dual witness in the compact unit ball for any
continuous pairing extending evaluation against weighted simple
curves. Only the upper annular intersection bound is needed. -/
theorem exists_foliationNorm_dual_of_simple_evaluation
    (i : FiniteMF o → FiniteMF o → ℝ)
    (hi : Continuous fun p : FiniteMF o × FiniteMF o => i p.1 p.2)
    (hz : ∀ F, i F (FiniteMF.zero o) = 0)
    (hw : ∀ F t α,
      i F (FiniteMF.weighted (teichNormSq_weightedCurve_ne_top hg hex o) t α) =
        (t : ℝ) * (F.1 α).toReal)
    (x : TeichM S A hg hex) (F : FiniteMF o) :
    ∃ H, foliationNorm hg hex x H ≤ 1 ∧ foliationNorm hg hex x F ≤ i F H := by
  induction x using Quotient.inductionOn with
  | h m =>
    let x : TeichM S A hg hex := Quotient.mk _ m
    let B := {H : FiniteMF o | foliationNorm hg hex x H ≤ 1}
    have hZero : FiniteMF.zero o ∈ B := by
      change Real.sqrt (normSq m (0 : SimpleClass A → ℝ≥0∞)).toReal ≤ 1
      simp [normSq]
    have hCont : Continuous (i F) := hi.comp (continuous_const.prodMk continuous_id)
    obtain ⟨H, hH, hMax⟩ := (isCompact_foliationNorm_unitBall hg hex x).exists_isMaxOn
      ⟨FiniteMF.zero o, hZero⟩ hCont.continuousOn
    have hNonneg : 0 ≤ i F H := by
      have h : i F (FiniteMF.zero o) ≤ i F H := hMax hZero
      rwa [hz] at h
    have hTest (α : SimpleClass A) :
        Real.sqrt (α.mod m).toReal * (F.1 α).toReal ≤ i F H := by
      let t : ℝ≥0 := ⟨Real.sqrt (α.mod m).toReal, Real.sqrt_nonneg _⟩
      let L := FiniteMF.weighted (teichNormSq_weightedCurve_ne_top hg hex o) t α
      have hMod : (α.mod m) ≠ ⊤ := (α.mod_mem_Ioo hg hex m).2.ne
      have hT : (t : ℝ≥0∞) ^ 2 = α.mod m := by
        have hFinite : (t : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
        have hReal : ((t : ℝ≥0∞) ^ 2).toReal = (α.mod m).toReal := by
          rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
          exact Real.sq_sqrt ENNReal.toReal_nonneg
        exact le_antisymm
          ((ENNReal.toReal_le_toReal hFinite hMod).1 hReal.le)
          ((ENNReal.toReal_le_toReal hMod hFinite).1 hReal.ge)
      have hEq : L.1 = fun β => (t : ℝ≥0∞) * weightedCurve A 1 α β := by
        ext β
        simp [L, FiniteMF.weighted, weightedCurve]
      have hBound : teichNormSq x L.1 ≤ 1 := by
        calc
          teichNormSq x L.1 = (t : ℝ≥0∞) ^ 2 * teichNormSq x (weightedCurve A 1 α) :=
            (congrArg (teichNormSq x) hEq).trans (teichNormSq_scale x t _)
          _ = α.mod m * normSq m (weightedCurve A 1 α) :=
            congrArg (fun a : ℝ≥0∞ => a * normSq m (weightedCurve A 1 α)) hT
          _ ≤ 1 := ?_
        rw [mul_comm]
        exact normSq_weightedCurve_mul_mod_le_one m α
      have hL : L ∈ B := by
        change Real.sqrt (teichNormSq x L.1).toReal ≤ 1
        exact (Real.sqrt_le_iff.2 ⟨zero_le_one, by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hBound⟩)
      have hV := hMax hL
      change i F L ≤ i F H at hV
      rw [hw] at hV
      exact hV
    refine ⟨H, hH, Real.sqrt_le_iff.2 ⟨hNonneg, ?_⟩⟩
    change (normSq m F.1).toReal ≤ (i F H) ^ 2
    have hU : normSq m F.1 ≤ ENNReal.ofReal ((i F H) ^ 2) := ?_
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU).trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg _))
    · apply iSup_le
      intro α
      have hTerm : F.1 α ^ 2 * α.mod m ≠ ⊤ :=
        ne_top_of_le_ne_top (teichNormSq_ne_top hg hex F x) (le_normSq m F.1 α)
      apply (ENNReal.toReal_le_toReal hTerm ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_pow]
      calc
        (F.1 α).toReal ^ 2 * (α.mod m).toReal =
            (Real.sqrt (α.mod m).toReal * (F.1 α).toReal) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
        _ ≤ (i F H) ^ 2 := pow_le_pow_left₀
          (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) (hTest α) 2

end Thurston.TeichM

