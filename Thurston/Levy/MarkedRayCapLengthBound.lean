module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # The common flat length inequality in the actual markings -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The definition of the marked foliation norm bounds intersection
with one curve by the norm times the inverse square root of modulus. -/
theorem foliation_value_le_sqrt_normSq_mul_modInv (m : MarkedStructure S)
    (F : SimpleClass A → ℝ≥0∞) (β : SimpleClass A)
    (hF : normSq m F ≠ ⊤) (hM0 : β.mod m ≠ 0) (hMf : β.mod m ≠ ⊤) :
    (F β).toReal ≤ Real.sqrt (normSq m F).toReal * Real.sqrt ((β.mod m)⁻¹).toReal := by
  have hb := le_normSq m F β
  have hB : F β ^ 2 ≤ normSq m F * (β.mod m)⁻¹ := by
    calc F β ^ 2 = (F β ^ 2 * β.mod m) * (β.mod m)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hM0 hMf, mul_one]
      _ ≤ _ := by gcongr
  have hBN : normSq m F * (β.mod m)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hF (by simpa using hM0)
  have hR := ENNReal.toReal_mono hBN hB
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at hR
  have h := Real.sqrt_le_sqrt hR
  rwa [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg] at h

/-- The vertical exponential bound and the marked distance bound
put both transverse directions on the same flat length scale. -/
theorem flat_length_le_of_marked_ray_norm_bounds
    (m₀ m : MarkedStructure S) {t : ℝ} (ht : 0 ≤ t)
    (hDist : MarkedStructure.teichDist (A : Set S) m m₀ ≤ t)
    (G H : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hV : normSq m G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hH : normSq m₀ H ≠ ⊤)
    (β : SimpleClass A) (hM0 : β.mod m ≠ 0) (hMf : β.mod m ≠ ⊤)
    {len : ℝ} (hLen : len ≤ Real.exp t * (G β).toReal + Real.exp (-t) * (H β).toReal) :
    len ≤ (Real.sqrt C.toReal + Real.sqrt (normSq m₀ H).toReal) *
      Real.sqrt ((β.mod m)⁻¹).toReal := by
  let v := ENNReal.ofReal (Real.exp (-(2 * t)))
  let h := ENNReal.ofReal (Real.exp (2 * t))
  have hFinV : C * v ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hFinH : h * normSq m₀ H ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH
  have hExp : ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S) m m₀)) ≤ h :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hDist]))
  have hHm : normSq m H ≤ h * normSq m₀ H :=
    (normSq_le_exp_teichDist m m₀ H).trans
      (by gcongr)
  have hVert := foliation_value_le_sqrt_normSq_mul_modInv m G β
    (ne_top_of_le_ne_top hFinV hV) hM0 hMf
  have hHoriz := foliation_value_le_sqrt_normSq_mul_modInv m H β
    (ne_top_of_le_ne_top hFinH hHm) hM0 hMf
  have hV' := Real.sqrt_le_sqrt (ENNReal.toReal_mono hFinV hV)
  have hH' := Real.sqrt_le_sqrt (ENNReal.toReal_mono hFinH hHm)
  change Real.sqrt (normSq m G).toReal ≤ Real.sqrt (C * v).toReal at hV'
  change Real.sqrt (normSq m H).toReal ≤ Real.sqrt (h * normSq m₀ H).toReal at hH'
  have hExpSqrt (u : ℝ) : Real.sqrt (Real.exp (2 * u)) = Real.exp u := by
    have he : (Real.exp u) ^ 2 = Real.exp (2 * u) := by
      rw [pow_two, ← Real.exp_add, show u + u = 2 * u by ring]
    rw [← he]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [ENNReal.toReal_mul, show v.toReal = Real.exp (-(2 * t)) from ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.sqrt_mul ENNReal.toReal_nonneg, show -(2 * t) = 2 * -t by ring, hExpSqrt] at hV'
  rw [ENNReal.toReal_mul, show h.toReal = Real.exp (2 * t) from ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.sqrt_mul (Real.exp_pos _).le, hExpSqrt] at hH'
  let M := Real.sqrt ((β.mod m)⁻¹).toReal
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hv : Real.exp t * (G β).toReal ≤ Real.sqrt C.toReal * M := by
    calc
      _ ≤ Real.exp t * ((Real.sqrt C.toReal * Real.exp (-t)) * M) :=
        mul_le_mul_of_nonneg_left (hVert.trans (mul_le_mul_of_nonneg_right hV' hM)) (Real.exp_pos _).le
      _ = _ := by rw [show Real.exp t * ((Real.sqrt C.toReal * Real.exp (-t)) * M) =
        (Real.exp t * Real.exp (-t)) * (Real.sqrt C.toReal * M) by ring, he, one_mul]
  have hh : Real.exp (-t) * (H β).toReal ≤ Real.sqrt (normSq m₀ H).toReal * M := by
    calc
      _ ≤ Real.exp (-t) * ((Real.exp t * Real.sqrt (normSq m₀ H).toReal) * M) :=
        mul_le_mul_of_nonneg_left (hHoriz.trans (mul_le_mul_of_nonneg_right hH' hM)) (Real.exp_pos _).le
      _ = _ := by rw [show Real.exp (-t) * ((Real.exp t * Real.sqrt (normSq m₀ H).toReal) * M) =
        (Real.exp t * Real.exp (-t)) * (Real.sqrt (normSq m₀ H).toReal * M) by ring, he, one_mul]
  exact hLen.trans ((add_le_add hv hh).trans_eq (add_mul _ _ _).symm)

end Thurston