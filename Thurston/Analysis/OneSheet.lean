module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! # One inverse sheet carries definite mass (`prop:thick-levy`, first step; Option 3, Stage 6.2)

Section "A disc on one inverse sheet": "The image of `K` contributes at least `a` to the mass on
`U'`, and over each point at most `N` branches contribute to this part. Hence some sheet above
`U` carries an amount bounded below … one may use `c/(2N area(U') C_U)`."

**Theorem** (`exists_branch_mass_ge`). Let `U'` have finite positive measure, and let branch
coefficients `b_i` have masses `m_i` (in the paper `m_i = ∫_U |b_i|`) with the mean-value bound
`|b_i| ≤ C m_i` on `U'` (`norm_le_setAverage_norm_ball`). Let `F ≥ 0` be the density of the part
of the mass coming from the compact set `K`, with `∫_{U'} F ≥ a > 0`. Suppose that at every point
of `U'`, `F` is at most the sum of `|b_i|` over a set of at most `N` branches
(`exists_ncard_fibre_le`; the set may depend on the point). Then some branch has
`m_i ≥ a / (2 N C μ(U'))`.
-/

open MeasureTheory

noncomputable section

namespace Thurston

/-- **Some branch carries definite mass.** -/
theorem exists_branch_mass_ge {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {U' : Set α}
    (hU'm : MeasurableSet U') (hU'fin : μ U' ≠ ⊤) (hU'pos : 0 < μ.real U')
    {b : ι → α → ℝ} {m : ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hmv : ∀ i, ∀ z ∈ U', |b i z| ≤ C * m i)
    {F : α → ℝ} (hF : IntegrableOn F U' μ) {a : ℝ} (ha : 0 < a)
    (hmass : a ≤ ∫ z in U', F z ∂μ) {N : ℕ} (hN : 0 < N)
    (hcount : ∀ z ∈ U', ∃ S : Finset ι, S.card ≤ N ∧ F z ≤ ∑ i ∈ S, |b i z|) :
    ∃ i, a / (2 * N * C * μ.real U') ≤ m i := by
  by_contra hcon
  push Not at hcon
  set c := a / (2 * N * C * μ.real U') with hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpt : ∀ z ∈ U', F z ≤ N * (C * c) := by
    intro z hz
    obtain ⟨S, hS, hFz⟩ := hcount z hz
    calc F z ≤ ∑ i ∈ S, |b i z| := hFz
      _ ≤ ∑ _i ∈ S, C * c := Finset.sum_le_sum fun i _ =>
          (hmv i z hz).trans (mul_le_mul_of_nonneg_left (hcon i).le hC.le)
      _ = S.card * (C * c) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (C * c) := by
          gcongr
  have hint : ∫ z in U', F z ∂μ ≤ ∫ z in U', N * (C * c) ∂μ :=
    setIntegral_mono_on hF (integrableOn_const hU'fin) hU'm hpt
  rw [setIntegral_const, smul_eq_mul] at hint
  have e : μ.real U' * (N * (C * c)) = a / 2 := by
    rw [hc]; field_simp
  linarith

end Thurston
