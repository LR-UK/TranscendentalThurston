module

public import Thurston.Teichmuller.RayDichotomy

@[expose] public section

/-! # Shortness of the marked cap classes on the same flat surface -/

open Set Filter Topology
open scoped ENNReal

namespace Thurston.FoliationData

variable {T M Q : Type*} [MetricSpace T] [TopologicalSpace M] [TopologicalSpace Q]
  {o : T} (F : FoliationData T M Q o)

/-- The generalised obstruction and nonexpansion turn the horizontal
and vertical length estimate into a bound using the marked norm at
the selected pullback level. -/
theorem flatLength_le_of_obstruction {σ : T → T} (hσ : LipschitzWith 1 σ)
    {q : Q} {B : ℝ} (hobs : F.IsObstruction σ q B) (H : M) (j : ℕ)
    (len : ℝ → M → ℝ)
    (hlen : ∀ t ≥ 0, ∀ β, len t β ≤
      Real.exp t * F.i (F.vert q) β + Real.exp (-t) * F.i H β)
    {t : ℝ} (ht : 0 ≤ t) (β : M) :
    len t β ≤ (B + F.N (σ^[j] (F.ray q 0)) H) * F.N (σ^[j] (F.ray q t)) β := by
  let x₀ := σ^[j] (F.ray q 0)
  let xt := σ^[j] (F.ray q t)
  have hd : dist x₀ xt ≤ t := by
    have h := (hσ.iterate j).dist_le_mul (F.ray q 0) (F.ray q t)
    simpa only [x₀, xt, one_pow, NNReal.coe_one, one_mul, F.geod q 0 t le_rfl ht,
      zero_sub, abs_neg, abs_of_nonneg ht] using h
  have hH : F.N xt H ≤ Real.exp t * F.N x₀ H :=
    (F.lip x₀ xt H).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hd) (F.N_nonneg _ _))
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hv : Real.exp t * F.i (F.vert q) β ≤ B * F.N xt β := by
    calc
      _ ≤ Real.exp t * (F.N xt (F.vert q) * F.N xt β) :=
        mul_le_mul_of_nonneg_left (F.i_le xt (F.vert q) β) (Real.exp_pos _).le
      _ ≤ Real.exp t * ((B * Real.exp (-t)) * F.N xt β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hobs t ht j) (F.N_nonneg _ _))
          (Real.exp_pos _).le
      _ = (Real.exp t * Real.exp (-t)) * (B * F.N xt β) := by ring
      _ = _ := by rw [he, one_mul]
  have hh : Real.exp (-t) * F.i H β ≤ F.N x₀ H * F.N xt β := by
    calc
      _ ≤ Real.exp (-t) * (F.N xt H * F.N xt β) :=
        mul_le_mul_of_nonneg_left (F.i_le xt H β) (Real.exp_pos _).le
      _ ≤ Real.exp (-t) * ((Real.exp t * F.N x₀ H) * F.N xt β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (F.N_nonneg _ _))
          (Real.exp_pos _).le
      _ = (Real.exp t * Real.exp (-t)) * (F.N x₀ H * F.N xt β) := by ring
      _ = _ := by rw [he, one_mul]
  calc len t β ≤ _ := hlen t ht β
    _ ≤ B * F.N xt β + F.N x₀ H * F.N xt β := add_le_add hv hh
    _ = _ := (add_mul _ _ _).symm

/-- Once the norm of a cap class vanishes along the selected level, so
does its length on the common flat surface. -/
theorem tendsto_flatLength_zero_of_marked_norm_decay {σ : T → T} (hσ : LipschitzWith 1 σ)
    {q : Q} {B : ℝ} (hobs : F.IsObstruction σ q B) (H : M) (j : ℕ)
    (len : ℝ → M → ℝ) (hnonneg : ∀ t β, 0 ≤ len t β)
    (hlen : ∀ t ≥ 0, ∀ β, len t β ≤
      Real.exp t * F.i (F.vert q) β + Real.exp (-t) * F.i H β)
    (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, 0 ≤ t n) (β : ℕ → M)
    (hN : Tendsto (fun n => F.N (σ^[j] (F.ray q (t n))) (β n)) atTop (𝓝 0)) :
    Tendsto (fun n => len (t n) (β n)) atTop (𝓝 0) := by
  have hmain := hN.const_mul (B + F.N (σ^[j] (F.ray q 0)) H)
  rw [mul_zero] at hmain
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun n => hnonneg (t n) (β n))
    (ht.mono fun n hn => F.flatLength_le_of_obstruction hσ hobs H j len hlen hn (β n))

end Thurston.FoliationData


namespace Thurston

/-- The geometric modulus tending to infinity forces the real norm of
the moving curve class to tend to zero by modulus duality. -/
theorem tendsto_curveNorm_zero_of_tendsto_modulus_top
    (norm : ℕ → ℝ) (modulus : ℕ → ℝ≥0∞)
    (hnonneg : ∀ n, 0 ≤ norm n)
    (hdual : ∀ n, ENNReal.ofReal (norm n ^ 2) * modulus n = 1)
    (hmod : Tendsto modulus atTop (𝓝 ⊤)) :
    Tendsto norm atTop (𝓝 0) := by
  have hzero (n : ℕ) : modulus n ≠ 0 := by
    intro hn
    simpa [hn] using hdual n
  have htop (n : ℕ) : modulus n ≠ ⊤ := by
    intro hn
    by_cases heq : ENNReal.ofReal (norm n ^ 2) = 0
    · simpa [hn, heq] using hdual n
    · simpa [hn, ENNReal.mul_top heq] using hdual n
  have hrec (n : ℕ) : ENNReal.ofReal (norm n ^ 2) = (modulus n)⁻¹ := by
    calc
      _ = ((modulus n)⁻¹ * modulus n) * ENNReal.ofReal (norm n ^ 2) := by
        rw [ENNReal.inv_mul_cancel (hzero n) (htop n), one_mul]
      _ = (modulus n)⁻¹ * (ENNReal.ofReal (norm n ^ 2) * modulus n) := by ac_rfl
      _ = _ := by rw [hdual, mul_one]
  have heq (n : ℕ) : norm n = Real.sqrt ((modulus n)⁻¹ : ℝ≥0∞).toReal := by
    have h := congrArg ENNReal.toReal (hrec n)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact (Real.sqrt_sq (hnonneg n)).symm.trans (congrArg Real.sqrt h)
  have hinv : Tendsto (fun n => (modulus n)⁻¹) atTop (𝓝 0) :=
    ENNReal.inv_top ▸ tendsto_inv_iff.2 hmod
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hinv
  have hlim := (Real.continuous_sqrt.tendsto _).comp hreal
  have hlim' : Tendsto (fun n => Real.sqrt ((modulus n)⁻¹ : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero] using hlim
  exact hlim'.congr fun n => (heq n).symm

end Thurston
