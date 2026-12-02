module

public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

@[expose] public section

/-! # The Perron vector of a Thurston matrix

First step of the proof of `prop:ordinary-ray`. If the Thurston matrix `T` of a
nonempty stable multicurve has spectral radius at least one, there is a nonzero
nonnegative vector `v` with `T v = λ v` for some `λ ≥ 1`.

The spectral radius of the real matrix `T` is taken, as in Mathlib, for `T`
viewed as a complex matrix. The input is the Perron–Frobenius theorem for
nonnegative matrices from Tau Ceti (`Matrix.exists_mulVec_eq_smul_of_nonneg`).
-/

open Matrix

namespace Thurston

variable {n : Type*} [Fintype n] [Nonempty n]

/-- **Perron vector at spectral radius `≥ 1`.** -/
theorem exists_perron_vector_of_one_le_spectralRadius {T : Matrix n n ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hρ : 1 ≤ spectralRadius ℂ (T.map (↑) : Matrix n n ℂ)) :
    ∃ l : ℝ, 1 ≤ l ∧ ∃ v : n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ T *ᵥ v = l • v := by
  obtain ⟨r, -, hρr, v, hv, hv0, hTv⟩ := exists_mulVec_eq_smul_of_nonneg hT
  refine ⟨r, ?_, v, hv, hv0, hTv⟩
  rw [hρr] at hρ
  exact ENNReal.one_le_ofReal.1 hρ

end Thurston
