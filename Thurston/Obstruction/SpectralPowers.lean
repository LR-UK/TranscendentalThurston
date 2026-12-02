module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Spectral radius below one forces matrix powers to zero (stage 5, cylinder branch)

**Theorem** (`tendsto_pow_entry_of_spectralRadius_lt_one`). Let `T` be a real square matrix whose
spectral radius, as a complex matrix, is less than `1`. Then every entry of `T^k` tends to `0`.

**Corollary** (`one_le_spectralRadius_of_pow_mulVec_ge`). Suppose some coordinate of `T^k m` is
at least a fixed `c > 0` for every `k`. Then `ρ(T) ≥ 1`. The cylinder branch uses this to turn
a fixed positive lower bound on the moduli of lifted cylinders into a Thurston obstruction
(`docs` stage 5).

**Proof.** Use Gelfand's formula for the `L∞`-operator norm on complex matrices. Take
`ρ < r < 1`: eventually `‖B^k‖^{1/k} < r`, so `‖B^k‖ ≤ r^k`. Each entry is bounded by the norm.
-/

open Filter Topology
open scoped ENNReal

namespace Thurston

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entries of the powers of a matrix of spectral radius `< 1` decay geometrically. -/
theorem eventually_norm_pow_entry_le {B : Matrix n n ℂ} (hρ : spectralRadius ℂ B < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ k in atTop, ∀ i j, ‖(B ^ k) i j‖ ≤ r ^ k := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ (Matrix n n ℂ)
  obtain ⟨r, hr0, hρr, hr1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ
  have hr1' : r < 1 := by
    simpa using hr1
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
  have hev := hG.eventually (gt_mem_nhds hρr)
  refine ⟨r, hr0, hr1', ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1 i j
  have h1 : ‖B ^ k‖ ^ (1 / k : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _)).1 hk
  have h2 : ‖B ^ k‖ ≤ r ^ k := by
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have e : ‖B ^ k‖ = (‖B ^ k‖ ^ (1 / k : ℝ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hpos.ne',
        Real.rpow_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1.le k
  calc ‖(B ^ k) i j‖ ≤ ‖B ^ k‖ := by
        have := Matrix.nnNorm_apply_le_linfty_opNNNorm (B ^ k) i j
        exact_mod_cast this
    _ ≤ r ^ k := h2

/-- **Spectral radius below one forces the powers to zero** (entrywise). -/
theorem tendsto_pow_entry_of_spectralRadius_lt_one {T : Matrix n n ℝ}
    (hρ : spectralRadius ℂ (T.map (↑) : Matrix n n ℂ) < 1) (i j : n) :
    Tendsto (fun k : ℕ => (T ^ k) i j) atTop (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hev⟩ := eventually_norm_pow_entry_le hρ
  have hmap : ∀ k : ℕ, ((T.map (↑) : Matrix n n ℂ) ^ k) = (T ^ k).map (↑) := fun k => by
    have := (Complex.ofRealHom.mapMatrix (m := n)).map_pow T k
    change (T.map ⇑Complex.ofRealHom) ^ k = (T ^ k).map ⇑Complex.ofRealHom
    exact this.symm
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  filter_upwards [hev] with k hk
  have := hk i j
  rw [hmap k, Matrix.map_apply, Complex.norm_real] at this
  exact this

/-- **A coordinate of `T^k m` bounded below forces `ρ(T) ≥ 1`.** -/
theorem one_le_spectralRadius_of_pow_mulVec_ge {T : Matrix n n ℝ} (m : n → ℝ) (α : n) {c : ℝ}
    (hc : 0 < c) (h : ∀ k : ℕ, c ≤ ((T ^ k).mulVec m) α) :
    1 ≤ spectralRadius ℂ (T.map (↑) : Matrix n n ℂ) := by
  by_contra hlt
  push_neg at hlt
  have hlim : Tendsto (fun k : ℕ => ((T ^ k).mulVec m) α) atTop (𝓝 0) := by
    simp only [Matrix.mulVec, dotProduct]
    have := tendsto_finsetSum (Finset.univ : Finset n) fun j _ =>
      (tendsto_pow_entry_of_spectralRadius_lt_one hlt α j).mul_const (m j)
    simpa using this
  have := ge_of_tendsto hlim (Eventually.of_forall h)
  linarith


/-- **Skeleton of `thm:cylinder-obstruction`.** Suppose that for every depth `k ≥ 1` the normalised
moduli `f k t = e^{-2t} Mod_{σ^k X_t}(γ)` converge to `(T^k m)_γ` as `t → ∞`
(`eq:cylinder-asymptotic`), and are bounded below by `c > 0` for `t ≥ 0` (`eq:cylinder-weight`,
`c = w_γ²/C`). Then the Thurston matrix has spectral radius at least one. -/
theorem one_le_spectralRadius_of_tendsto {T : Matrix n n ℝ} (m : n → ℝ) (γ : n) {c : ℝ}
    (hc : 0 < c) (f : ℕ → ℝ → ℝ)
    (hlim : ∀ k : ℕ, 1 ≤ k → Tendsto (f k) atTop (𝓝 (((T ^ k).mulVec m) γ)))
    (hlow : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t → c ≤ f k t) :
    1 ≤ spectralRadius ℂ (T.map (↑) : Matrix n n ℂ) := by
  refine one_le_spectralRadius_of_pow_mulVec_ge (T.mulVec m) γ hc fun k => ?_
  rw [Matrix.mulVec_mulVec, ← pow_succ]
  exact ge_of_tendsto (hlim (k + 1) (by omega))
    (Filter.eventually_atTop.2 ⟨0, fun t ht => hlow (k + 1) (by omega) t ht⟩)

end Thurston
