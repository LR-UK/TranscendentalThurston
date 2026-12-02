module

public import Thurston.Analysis.WeightedLength
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-! # Cost along a path from a coupled lower bound (Q0002 step L5(c))

The dyadic trajectory cost needs a lower bound for the weighted variation that couples the weight
and the speed. Near a zero of `q`, the weight `2^{-j} |q|^{1/2} / (C σ)` is small while the
background speed of a flat-unit-speed trajectory is large, and only their product is bounded below.

**Theorem** (`wVarOn_ge_of_lower`). Suppose:
* the weight is at least `F ∘` (parameter) along `γ`, with `F` continuous and positive on `[a, b]`;
* the variation on every subinterval is at least `∫ G`;
* `F · G ≥ κ` pointwise.

Then `wVarOn w γ [a, b] ≥ (κ / 4) (b - a)`; no measurability of `G` is needed.

**Proof.** Take a uniform partition so fine that `F` varies by less than half its minimum on each
piece. On a piece `J`, `inf_J w ∘ γ ≥ F(r)/2` for every `r ∈ J`. So
`wVarOn_J ≥ (inf_J ofReal(F/2)) · eVar_J ≥ ∫_J (F/4) G ≥ (κ/4) |J|` (the finite envelope avoids measurability of `G`). Finite superadditivity
(`sum_wVarOn_Icc_le`) sums the pieces.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

variable {α : Type*} [PseudoMetricSpace α]

/-- **Coupled lower bound for weighted variation.** -/
theorem wVarOn_ge_of_lower (w : α → ℝ≥0∞) (γ : ℝ → α) {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hFc : ContinuousOn F (Icc a b)) (hFpos : ∀ r ∈ Icc a b, 0 < F r) {G : ℝ → ℝ≥0∞}
    (hvar : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∫⁻ r in Icc s t, G r ≤ eVariationOn γ (Icc s t))
    (hw : ∀ r ∈ Icc a b, ENNReal.ofReal (F r) ≤ w (γ r)) {κ : ℝ≥0∞}
    (hFG : ∀ r ∈ Icc a b, κ ≤ ENNReal.ofReal (F r) * G r) :
    κ / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w γ (Icc a b) := by
  -- the minimum of `F` and uniform continuity
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hFc
  set m := F r₀ with hm
  have hm0 : 0 < m := hFpos r₀ hr₀
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFc) (m / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  set N' : ℕ := N + 1 with hN'
  have hN'pos : (0 : ℝ) < N' := by positivity
  set h : ℝ := (b - a) / N' with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hN'pos.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN'pos]
    have := (div_lt_iff₀ hδ).1 hN
    push_cast [hN']
    nlinarith
  set t : ℕ → ℝ := fun k => a + k * h with ht
  have htmono : Monotone t := fun i j hij => by
    simp only [ht]; gcongr
  have ht0 : t 0 = a := by simp [ht]
  have htN : t N' = b := by
    simp only [ht, hh]; field_simp; ring
  have htmem : ∀ k ≤ N', a ≤ t k ∧ t k ≤ b := fun k hk => by
    refine ⟨by simp only [ht]; nlinarith, ?_⟩
    have : t k ≤ t N' := htmono hk
    rwa [htN] at this
  -- the bound on one piece
  have hpiece : ∀ k < N', κ / 4 * ENNReal.ofReal h ≤ wVarOn w γ (Icc (t k) (t (k + 1))) := by
    intro k hk
    have hk1 := htmem k hk.le
    have hk2 := htmem (k + 1) hk
    have hJ : Icc (t k) (t (k + 1)) ⊆ Icc a b := Icc_subset_Icc hk1.1 hk2.2
    have hlen : t (k + 1) - t k = h := by simp only [ht]; push_cast; ring
    -- `F r' ≥ F r / 2` on the piece
    have hFJ : ∀ r ∈ Icc (t k) (t (k + 1)), ∀ r' ∈ Icc (t k) (t (k + 1)), F r / 2 ≤ F r' := by
      intro r hr r' hr'
      have hd : dist r r' < δ := by
        rw [Real.dist_eq]
        have : |r - r'| ≤ t (k + 1) - t k := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
        linarith
      have hF := hUC r (hJ hr) r' (hJ hr') hd
      rw [Real.dist_eq, abs_lt] at hF
      have := hmin (hJ hr)
      simp only [mem_ofPred_eq] at this
      linarith [hF.1]
    -- a finite lower envelope of the weight on the piece
    set I := ⨅ r' ∈ Icc (t k) (t (k + 1)), ENNReal.ofReal (F r' / 2) with hI
    have hkJ : t k ∈ Icc (t k) (t (k + 1)) := ⟨le_rfl, htmono k.le_succ⟩
    have hItop : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le (t k) hkJ)
    have hIw : I ≤ ⨅ r' ∈ Icc (t k) (t (k + 1)), w (γ r') :=
      le_iInf₂ fun r' hr' => (iInf₂_le r' hr').trans
        ((ENNReal.ofReal_le_ofReal (by linarith [hFpos r' (hJ hr')])).trans (hw r' (hJ hr')))
    have hIlo : ∀ r ∈ Icc (t k) (t (k + 1)), ENNReal.ofReal (F r / 4) ≤ I := fun r hr =>
      le_iInf₂ fun r' hr' => ENNReal.ofReal_le_ofReal (by linarith [hFJ r hr r' hr'])
    calc κ / 4 * ENNReal.ofReal h
        = ∫⁻ _ in Icc (t k) (t (k + 1)), κ / 4 := by
          rw [setLIntegral_const, Real.volume_Icc, hlen]
      _ ≤ ∫⁻ r in Icc (t k) (t (k + 1)), I * G r := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          calc κ / 4 ≤ ENNReal.ofReal (F r) * G r / 4 := by
                gcongr; exact hFG r (hJ hr)
            _ = ENNReal.ofReal (F r / 4) * G r := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
                simp only [div_eq_mul_inv]; ring
            _ ≤ I * G r := by gcongr; exact hIlo r hr
      _ = I * ∫⁻ r in Icc (t k) (t (k + 1)), G r := lintegral_const_mul' _ _ hItop
      _ ≤ I * eVariationOn γ (Icc (t k) (t (k + 1))) := by
          gcongr; exact hvar _ _ hk1.1 (htmono k.le_succ) hk2.2
      _ ≤ (⨅ r' ∈ Icc (t k) (t (k + 1)), w (γ r')) * eVariationOn γ (Icc (t k) (t (k + 1))) := by
          gcongr
      _ ≤ wVarOn w γ (Icc (t k) (t (k + 1))) :=
          inf_mul_eVariationOn_le_wVarOn w γ ordConnected_Icc
  calc κ / 4 * ENNReal.ofReal (b - a)
      = ∑ _k ∈ Finset.range N', κ / 4 * ENNReal.ofReal h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (N' : ℝ≥0∞), mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hh0]
        congr 2
        rw [hh]; field_simp
    _ ≤ ∑ k ∈ Finset.range N', wVarOn w γ (Icc (t k) (t (k + 1))) :=
        Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
    _ ≤ wVarOn w γ (Icc (t 0) (t N')) := sum_wVarOn_Icc_le w γ htmono N'
    _ = wVarOn w γ (Icc a b) := by rw [ht0, htN]

end Thurston
