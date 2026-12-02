module

public import Thurston.Levy.StableSubsequenceConcentration

@[expose] public section

/-! # One buffered chart receives positive compact-part mass -/

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

namespace Thurston

/-- A finite family of placed discs covers the compact part apart from
a region with vanishing mass. One of those discs then receives fixed
positive mass on a subsequence. -/
theorem exists_positive_disc_of_finite_mass_cover
    {I : Type*} [Fintype I] {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (μ : ∀ n, Measure (Y n)) (K O : ∀ n, Set (Y n)) (D : ∀ n, I → Set (Y n))
    {a : ℝ} (ha : 0 < a) (hMass : ∀ᶠ n in atTop, ENNReal.ofReal a ≤ μ n (K n))
    (hO : Tendsto (fun n => μ n (O n)) atTop (𝓝 0))
    (hCover : ∀ᶠ n in atTop, K n \ O n ⊆ ⋃ i, D n i) :
    ∃ i : I, ∃ (b : ℝ) (σ : ℕ → ℕ), 0 < b ∧ StrictMono σ ∧
      ∀ n, ENNReal.ofReal b ≤ μ (σ n) (D (σ n) i) := by
  classical
  let N : ℝ := Fintype.card I
  let b := a / (2 * (N + 1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hb : 0 < b := div_pos ha (by positivity)
  have hNb : N * b < a / 2 := by
    have hEq : 2 * (N + 1) * b = a := by
      unfold b
      field_simp
    nlinarith [mul_nonneg hN hb.le]
  have hSmall : ∀ᶠ n in atTop, μ n (O n) ≤ ENNReal.ofReal (a / 2) :=
    ENNReal.tendsto_nhds_zero.1 hO (ENNReal.ofReal (a / 2)) (ENNReal.ofReal_pos.2 (by positivity))
  have hEv : ∀ᶠ n in atTop, ∃ i : I, ENNReal.ofReal b ≤ μ n (D n i) := by
    filter_upwards [hMass, hSmall, hCover] with n hm hs hc
    by_contra! hnone
    have hf : K n ⊆ O n ∪ ⋃ i, D n i := by
      intro x hx
      by_cases hxO : x ∈ O n
      · exact Or.inl hxO
      · exact Or.inr (hc ⟨hx, hxO⟩)
    have hSum : (∑' i, μ n (D n i)) ≤ ENNReal.ofReal (N * b) := by
      calc (∑' i, μ n (D n i)) ≤ ∑' _ : I, ENNReal.ofReal b :=
            ENNReal.tsum_le_tsum fun i => (hnone i).le
        _ = ENNReal.ofReal (N * b) := by simp [N, ENNReal.ofReal_mul hN, nsmul_eq_mul]
    have hBound : μ n (K n) ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (N * b) :=
      (measure_mono hf).trans ((measure_union_le _ _).trans
        (add_le_add hs ((measure_iUnion_le _).trans hSum)))
    have hLt : ENNReal.ofReal (a / 2) + ENNReal.ofReal (N * b) < ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hN hb.le)]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith)
    exact (hm.trans hBound).not_gt hLt
  have hi : ∃ i : I, ∃ᶠ n in atTop, ENNReal.ofReal b ≤ μ n (D n i) := by
    by_contra! h
    have hall : ∀ᶠ n in atTop, ∀ i : I, μ n (D n i) < ENNReal.ofReal b :=
      Filter.eventually_all.2 h
    obtain ⟨n, ⟨i, hi⟩, hn⟩ := (hEv.and hall).exists
    exact (hn i).not_ge hi
  obtain ⟨i, hi⟩ := hi
  obtain ⟨σ, hσ, hbσ⟩ := extraction_of_frequently_atTop hi
  exact ⟨i, b, σ, hb, hσ, hbσ⟩

end Thurston
