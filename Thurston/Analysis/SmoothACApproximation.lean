module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Smooth approximation of absolutely continuous coordinates -/

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval

noncomputable section
namespace Thurston

/-- An absolutely continuous chart coordinate can be approximated
uniformly and in derivative L¹ by a C¹ coordinate with the same endpoints. -/
theorem exists_contDiff_approximation_of_absolutelyContinuous
    {p : ℝ → ℂ} {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hp : AbsolutelyContinuousOnInterval p a b) :
    ∃ Q : ℝ → ℂ, ContDiff ℝ 1 Q ∧ Q a = p a ∧ Q b = p b ∧
      (∀ t ∈ Icc a b, ‖p t - Q t‖ ≤ 2 * ε) ∧
      (∫ t in a..b, ‖deriv p t - deriv Q t‖) ≤ 2 * ε := by
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hD := hp.intervalIntegrable_deriv_of_finiteDimensional
  have hD' : Integrable (deriv p) μ := hD.1
  obtain ⟨g, -, hApprox, hg, -⟩ := hD'.exists_hasCompactSupport_integral_sub_le hε
  have hgI : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hErr : (∫ t in a..b, ‖deriv p t - g t‖) ≤ ε := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact hApprox
  let E := p b - p a - ∫ t in a..b, g t
  let c : ℂ := (b - a)⁻¹ • E
  let G (t : ℝ) := g t + c
  have hG : Continuous G := hg.add continuous_const
  let Q (t : ℝ) := p a + ∫ u in a..t, G u
  have hDerivative (t : ℝ) : HasDerivAt Q (G t) t :=
    (hG.integral_hasStrictDerivAt a t).hasDerivAt.const_add (p a)
  have hQ : ContDiff ℝ 1 Q := contDiff_one_iff_deriv.2
    ⟨fun t => (hDerivative t).differentiableAt, by
      have hEq : deriv Q = G := funext fun t => (hDerivative t).deriv
      rwa [hEq]⟩
  have hC : (b - a) • c = E := by
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul]
  have hEnd : Q b = p b := by
    dsimp only [Q, G]
    rw [intervalIntegral.integral_add hgI intervalIntegrable_const,
      intervalIntegral.integral_const, hC]
    dsimp [E]
    abel
  have hFTC : (∫ t in a..b, deriv p t) = p b - p a :=
    hp.integral_deriv_eq_sub_of_finiteDimensional
  have hE : ‖E‖ ≤ ε := by
    change ‖p b - p a - (∫ t in a..b, g t)‖ ≤ ε
    rw [← hFTC, ← intervalIntegral.integral_sub hD hgI]
    exact (intervalIntegral.norm_integral_le_integral_norm hab.le).trans hErr
  have hL : (∫ t in a..b, ‖deriv p t - G t‖) ≤ 2 * ε := by
    have hL₀ : ∀ t : ℝ, ‖deriv p t - G t‖ ≤ ‖deriv p t - g t‖ + ‖c‖ := by
      intro t
      change ‖deriv p t - (g t + c)‖ ≤ _
      rw [← sub_sub]
      exact norm_sub_le _ _
    calc
      _ ≤ ∫ t in a..b, ‖deriv p t - g t‖ + ‖c‖ :=
        intervalIntegral.integral_mono_on hab.le ((hD.sub (hG.intervalIntegrable a b)).norm)
          (((hD.sub hgI).norm).add intervalIntegrable_const) (fun t _ => hL₀ t)
      _ = (∫ t in a..b, ‖deriv p t - g t‖) + ‖E‖ := by
        rw [intervalIntegral.integral_add (hD.sub hgI).norm intervalIntegrable_const,
          intervalIntegral.integral_const]
        congr 1
        have hPos : 0 ≤ b - a := sub_nonneg.2 hab.le
        dsimp only [c]
        rw [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hPos),
          ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_mul]
      _ ≤ 2 * ε := by linarith [add_le_add hErr hE]
  refine ⟨Q, hQ, by simp [Q], hEnd, ?_, ?_⟩
  · intro t ht
    have hp' : AbsolutelyContinuousOnInterval p a t :=
      hp.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl ht.2)
    have htFTC := hp'.integral_deriv_eq_sub_of_finiteDimensional
    have hEq : p t - Q t = ∫ u in a..t, deriv p u - G u := by
      rw [intervalIntegral.integral_sub hp'.intervalIntegrable_deriv_of_finiteDimensional
        (hG.intervalIntegrable a t), htFTC]
      dsimp [Q]
      abel
    rw [hEq]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((hD.sub (hG.intervalIntegrable a b)).norm)).trans hL)
  · simpa only [(funext fun t => (hDerivative t).deriv : deriv Q = G)] using hL

end Thurston
