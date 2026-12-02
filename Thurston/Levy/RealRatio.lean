module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Limits of the chosen sheet are multiples of the pullback (`prop:thick-levy`; Stage 7.1)

Manuscript, "Continuing the sheet": "On this disc `eq:angle` makes `R_j/L_j^*Q` nonnegative real.
The ratio is holomorphic and therefore constant. By continuation, `R_j = c_j L_j^*Q`, `c_j > 0` …
Every sheet over an ordinary disc thus carries the same positive `R_j`-area. Finite total area
proves that `L_j` has finite degree."

* `eq_const_of_im_eq_zero`: a holomorphic function with real values on a connected open set is
  constant (Mathlib's open mapping theorem, `AnalyticOnNhd.is_constant_or_isOpen`).
* `eqOn_const_mul_of_ratio_real`: if `R/Q` is real on a nonempty open `D ⊆ U` where `Q ≠ 0`, then
  `R = c Q` on all of the connected `U` for one real `c` (identity theorem).
* `card_le_of_sheet_mass`: finitely many disjoint sheets, each of mass `m > 0`, with total at most
  `E`, number at most `E/m`. This is the finite-degree step.
-/

open Set Filter Topology

namespace Thurston

/-- A holomorphic function with real values on a connected open set is constant. -/
theorem eq_const_of_im_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (him : ∀ z ∈ U, (f z).im = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ z ∈ U, f z = f z₀ := by
  rcases hf.is_constant_or_isOpen hc with ⟨w, hw⟩ | hopen
  · intro z hz; rw [hw z hz, hw z₀ hz₀]
  · exfalso
    have ho := hopen U subset_rfl hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho (f z₀) (mem_image_of_mem f hz₀)
    have hmem : f z₀ + (ε / 2 : ℝ) * Complex.I ∈ f '' U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith)
    obtain ⟨z, hz, hfz⟩ := hmem
    have h1 := him z hz
    rw [hfz] at h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, him z₀ hz₀, zero_add] at h1
    linarith

/-- **The ratio is a real constant.** If `R/Q` is real on a nonempty open `D ⊆ U` where `Q ≠ 0`,
and `U` is connected, then `R = c Q` on `U` for a real constant `c`. -/
theorem eqOn_const_mul_of_ratio_real {R Q : ℂ → ℂ} {U D : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hR : AnalyticOnNhd ℂ R U) (hQ : AnalyticOnNhd ℂ Q U)
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hDU : D ⊆ U) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hQ0 : ∀ z ∈ D, Q z ≠ 0) (hreal : ∀ z ∈ D, (R z / Q z).im = 0) :
    ∃ c : ℝ, ∀ z ∈ U, R z = c * Q z := by
  have hratio : AnalyticOnNhd ℂ (fun z => R z / Q z) D := fun z hz =>
    (hR z (hDU hz)).div (hQ z (hDU hz)) (hQ0 z hz)
  have hconst := eq_const_of_im_eq_zero hDo hDc hratio hreal hz₀
  set c := R z₀ / Q z₀ with hcdef
  have hcre : c = ((c.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact hreal z₀ hz₀)
  refine ⟨c.re, ?_⟩
  -- `R - c Q` vanishes on the open set `D`, hence on `U`
  have hzero : ∀ z ∈ D, R z - c * Q z = 0 := fun z hz => by
    have := hconst z hz
    rw [← this, div_mul_cancel₀ _ (hQ0 z hz), sub_self]
  have hev : (fun z => R z - c * Q z) =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hDo.mem_nhds hz₀) hzero
  have hall := (hR.sub (analyticOnNhd_const.mul hQ)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (hDU hz₀) hev
  intro z hz
  have := hall hz
  simp only at this
  rw [← hcre]
  exact sub_eq_zero.1 this

/-- **Finite degree from finite area.** Finitely many sheets, each carrying mass `m > 0`, with
total mass at most `E`: their number is at most `E/m`. -/
theorem card_le_of_sheet_mass {ι : Type*} (s : Finset ι) (mass : ι → ℝ) {m E : ℝ} (hm : 0 < m)
    (heach : ∀ i ∈ s, m ≤ mass i) (htotal : ∑ i ∈ s, mass i ≤ E) :
    (s.card : ℝ) ≤ E / m := by
  rw [le_div_iff₀ hm]
  calc (s.card : ℝ) * m = ∑ _i ∈ s, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, mass i := Finset.sum_le_sum heach
    _ ≤ E := htotal

end Thurston
