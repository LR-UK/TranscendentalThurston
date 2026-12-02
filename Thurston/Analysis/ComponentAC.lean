module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # The moving-set estimate `eq:component-ac` (Stage 6)

In the fixed markings the transported measures `λ_t = (H_0)_*(ν_t|_{V_0})` on `X_0` satisfy:
- `eq:variation`: for every `ε > 0` there is `s` with `λ_t(B) ≤ λ_s(B) + ε` for all `t ≥ s` and all
  measurable `B`. This is the total-variation Cauchy property (`integral_abs_sub_le_variation`).
- for each fixed `s`, `λ_s` is finite and absolutely continuous with respect to the flat area
  `μ = |q|`.

**Theorem** (`component_ac`). If `μ(B_n) → 0` and `t_n → ∞`, then `λ_{t_n}(B_n) → 0` for arbitrary
measurable `B_n`. Since the affine deformation preserves flat area, this is `eq:component-ac`,
transported to `X_0`.

**Proof.** Fix `s` with variation `< ε/2` beyond `s`. Then use absolute continuity of the single
finite measure `λ_s`: by Radon–Nikodym, `λ_s(B_n) = ∫_{B_n} dλ_s/dμ dμ → 0`.
-/

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- **`eq:component-ac`**, abstract form on the fixed surface. -/
theorem component_ac {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)] (hac : ∀ s, lam s ≪ μ)
    (hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s : ℝ, ∀ t ≥ s, ∀ B : Set X, MeasurableSet B →
      lam t B ≤ lam s B + ε)
    {B : ℕ → Set X} (hBm : ∀ n, MeasurableSet (B n))
    (hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => lam (t n) (B n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨s, hs⟩ := hTV (ε / 2) hε2
  have hsn : Tendsto (fun n => lam s (B n)) atTop (𝓝 0) := by
    have e : ∀ n, lam s (B n) = ∫⁻ x in B n, (lam s).rnDeriv μ x ∂μ := fun n => by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (lam s) μ (hac s)]
      rw [withDensity_apply _ (hBm n)]
    simp_rw [e]
    exact tendsto_setLIntegral_zero
      (ne_top_of_le_ne_top (measure_ne_top _ _) Measure.lintegral_rnDeriv_le) hB
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsn (ε / 2) hε2, ht.eventually_ge_atTop s]
    with n h1 h2
  calc lam (t n) (B n) ≤ lam s (B n) + ε / 2 := hs (t n) h2 (B n) (hBm n)
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-- Total variation bounds set measures: if `∫ |f - g| ≤ η` then `∫_B f ≤ ∫_B g + η`. -/
theorem withDensity_le_add_of_integral_abs_sub_le {α : Type*} [MeasurableSpace α]
    {m : Measure α} {f g : α → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f m) (hg : Integrable g m) {η : ℝ} (h : ∫ x, |f x - g x| ∂m ≤ η)
    {B : Set α} (hB : MeasurableSet B) :
    m.withDensity (fun x => ENNReal.ofReal (f x)) B ≤
      m.withDensity (fun x => ENNReal.ofReal (g x)) B + ENNReal.ofReal η := by
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  have hpt : ∀ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (g x) + ENNReal.ofReal |f x - g x| :=
    fun x => (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f x - g x)])).trans
      (ENNReal.ofReal_add_le)
  calc ∫⁻ x in B, ENNReal.ofReal (f x) ∂m
      ≤ ∫⁻ x in B, (ENNReal.ofReal (g x) + ENNReal.ofReal |f x - g x|) ∂m := lintegral_mono hpt
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂m + ∫⁻ x in B, ENNReal.ofReal |f x - g x| ∂m :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp hgm) _
    _ ≤ ∫⁻ x in B, ENNReal.ofReal (g x) ∂m + ∫⁻ x, ENNReal.ofReal |f x - g x| ∂m := by
        gcongr ?_ + ?_
        · exact le_rfl
        · exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂m + ENNReal.ofReal (∫ x, |f x - g x| ∂m) := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => |f x - g x|) ((hf.sub hg).abs)
          (Eventually.of_forall fun x => abs_nonneg _)]
    _ ≤ _ := by gcongr

/-- **`eq:component-ac` for measures with densities**: the transported measures
`λ_t = ofReal(g_t) · m` with `L¹`-Cauchy densities (the output of `eq:variation`), each absolutely
continuous with respect to the flat area `μ`. -/
theorem component_ac_of_densities {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (m : Measure X) (g : ℝ → X → ℝ) (hgm : ∀ t, Measurable (g t)) (hgi : ∀ t, Integrable (g t) m)
    (hac : ∀ s, m.withDensity (fun x => ENNReal.ofReal (g s x)) ≪ μ)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, ∀ t ≥ s, ∫ x, |g t x - g s x| ∂m ≤ ε)
    {B : ℕ → Set X} (hBm : ∀ n, MeasurableSet (B n))
    (hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => m.withDensity (fun x => ENNReal.ofReal (g (t n) x)) (B n)) atTop (𝓝 0) := by
  haveI : ∀ t, IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (g t x)) := fun t =>
    isFiniteMeasure_withDensity_ofReal (hgi t).2
  refine component_ac μ (fun t => m.withDensity fun x => ENNReal.ofReal (g t x)) hac
    (fun ε hε => ?_) hBm hB ht
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun t _ B _ => by simp⟩
  obtain ⟨s, hs⟩ := hCauchy ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
  refine ⟨s, fun t ht B hB => ?_⟩
  have := withDensity_le_add_of_integral_abs_sub_le (hgm t) (hgm s) (hgi t) (hgi s) (hs t ht) hB
  rwa [ENNReal.ofReal_toReal hεt] at this

end Thurston
