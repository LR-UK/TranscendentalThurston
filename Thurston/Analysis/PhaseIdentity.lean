module

public import Thurston.Analysis.BeltramiTransition
public import Thurston.Analysis.DilatationLaws
public import Thurston.Analysis.PositiveConstant
public import LiZhongQC.Lemmas.Conformal

@[expose] public section

/-! # The phase identity in the plane (strict decrease, SD2)

Consider maps with `g₃ ∘ ℓ = γ ∘ g₁` on an open set `U`, where `g₁` and `g₃` are injective and
holomorphic. Suppose `μ_ℓ = k R̄/|R|` a.e. on `U` and `μ_γ = k Q̄/|Q|` a.e. on `g₁(U)`.

* `ae_phase_eq`: almost everywhere on `U`, `k R̄/|R| = k P̄/|P|` with `P = (Q ∘ g₁) · g₁'²`, the
  pullback of `Q dw²` by `g₁`.
  - **Proof.** The total dilatation laws (`complexDilatation_comp_left`/`_right`) give
    `μ_ℓ = μ_{g₃∘ℓ} = μ_{γ∘g₁} = (μ_γ ∘ g₁) · conj g₁'/g₁'` at every point. The a.e. hypothesis on
    `μ_γ` pulls back through the conformal `g₁` (`ae_comp_of_isKQC`). The algebra is the `(-1, 1)`
    transformation law of `k Q̄/|Q|`.
* `exists_pos_const_of_ae_phase_eq`: if `R`, `P` are holomorphic on a connected open set, `P` has
  no zeros, and `R̄/|R| = P̄/|P|` a.e., then `R = c P` for a constant `c > 0`. Here `R/P` is a.e. a
  positive real, so SD1 (`exists_pos_const_of_ae_real_pos`) applies.
-/

open MeasureTheory Filter Set Function Complex LiZhongQC
open scoped Topology ComplexConjugate

namespace Thurston

/-- The `(-1, 1)` transformation law of `k Q̄/|Q|` (no condition on `D`). -/
theorem phase_transform (k : ℝ) (Q D : ℂ) :
    (k : ℂ) * conj (Q * D ^ 2) / (‖Q * D ^ 2‖ : ℂ) =
      (k : ℂ) * conj Q / (‖Q‖ : ℂ) * (conj D / D) := by
  by_cases hD : D = 0
  · simp [hD]
  by_cases hQ : Q = 0
  · simp [hQ]
  have hQn : (‖Q‖ : ℂ) ≠ 0 := by simpa using hQ
  have hDc : conj D ≠ 0 := by simpa using hD
  have hDD : (‖D‖ : ℂ) ^ 2 = D * conj D := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [map_mul, map_pow, norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow, hDD]
  field_simp

/-- **The phase identity.** -/
theorem ae_phase_eq {ℓ g₁ g₃ γ R Q : ℂ → ℂ} {U U₃ : Set ℂ} {k : ℝ} (hU : IsOpen U)
    (hU₃ : IsOpen U₃) (hg₁ : DifferentiableOn ℂ g₁ U) (hg₁i : InjOn g₁ U)
    (hg₃ : DifferentiableOn ℂ g₃ U₃) (hg₃i : InjOn g₃ U₃) (hℓ : ContinuousOn ℓ U)
    (hℓU : MapsTo ℓ U U₃) (hcomm : ∀ z ∈ U, g₃ (ℓ z) = γ (g₁ z))
    (hμℓ : ∀ᵐ z ∂volume, z ∈ U → complexDilatation ℓ z = k * conj (R z) / ‖R z‖)
    (hμγ : ∀ᵐ w ∂volume, w ∈ g₁ '' U → complexDilatation γ w = k * conj (Q w) / ‖Q w‖) :
    ∀ᵐ z ∂volume, z ∈ U → (k : ℂ) * conj (R z) / ‖R z‖ =
      k * conj (Q (g₁ z) * deriv g₁ z ^ 2) / ‖Q (g₁ z) * deriv g₁ z ^ 2‖ := by
  have hγ' : ∀ᵐ z ∂volume, z ∈ U →
      complexDilatation γ (g₁ z) = k * conj (Q (g₁ z)) / ‖Q (g₁ z)‖ :=
    ae_comp_of_isKQC (isKQC_one_of_conformal hU ⟨hg₁, hg₁i, rfl⟩) hμγ
  filter_upwards [hμℓ, hγ'] with z h1 h2 hz
  -- derivatives
  have hd1 : DifferentiableAt ℂ g₁ z := hg₁.differentiableAt (hU.mem_nhds hz)
  have hs1 : HasStrictDerivAt g₁ (deriv g₁ z) z :=
    (hg₁.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  have hn1 : deriv g₁ z ≠ 0 := deriv_ne_zero_of_injOn hU hg₁ hg₁i hz
  have hzℓ : ℓ z ∈ U₃ := hℓU hz
  have hs3 : HasStrictDerivAt g₃ (deriv g₃ (ℓ z)) (ℓ z) :=
    (hg₃.analyticAt (hU₃.mem_nhds hzℓ)).hasStrictDerivAt
  have hn3 : deriv g₃ (ℓ z) ≠ 0 := deriv_ne_zero_of_injOn hU₃ hg₃ hg₃i hzℓ
  have hℓc : ContinuousAt ℓ z := hℓ.continuousAt (hU.mem_nhds hz)
  -- the dilatation laws
  have e1 : complexDilatation (g₃ ∘ ℓ) z = complexDilatation ℓ z :=
    complexDilatation_comp_left hs3 hn3 hℓc
  have e2 : complexDilatation (γ ∘ g₁) z =
      complexDilatation γ (g₁ z) * (conj (deriv g₁ z) / deriv g₁ z) :=
    complexDilatation_comp_right hs1 hn1
  have e3 : complexDilatation (g₃ ∘ ℓ) z = complexDilatation (γ ∘ g₁) z :=
    complexDilatation_congr (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hcomm w hw)
  rw [phase_transform, ← h1 hz, ← h2 hz, ← e1, e3, e2]

/-- **A.e. equal phases force a positive constant ratio.** -/
theorem exists_pos_const_of_ae_phase_eq {R P : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B)
    (hBc : IsPreconnected B) (hne : B.Nonempty) (hR : DifferentiableOn ℂ R B)
    (hP : DifferentiableOn ℂ P B) (hP0 : ∀ z ∈ B, P z ≠ 0)
    (h : ∀ᵐ z ∂volume, z ∈ B → conj (R z) / ‖R z‖ = conj (P z) / ‖P z‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ B, R z = c * P z := by
  have hdiv : DifferentiableOn ℂ (fun z => R z / P z) B := hR.div hP hP0
  obtain ⟨c, hc, hcB⟩ := exists_pos_const_of_ae_real_pos hB hBc hne hdiv (by
    filter_upwards [h] with z hz hzB
    have hPz := hP0 z hzB
    have hPn : (‖P z‖ : ℂ) ≠ 0 := by simpa using hPz
    have hRz : R z ≠ 0 := by
      intro h0
      have := hz hzB
      rw [h0] at this
      simp only [map_zero, norm_zero, Complex.ofReal_zero, div_zero] at this
      exact (div_ne_zero ((map_ne_zero _).2 hPz) hPn) this.symm
    have hRn : (‖R z‖ : ℂ) ≠ 0 := by simpa using hRz
    -- `R/P = |R|/|P|`
    have hq : R z / P z = ((‖R z‖ / ‖P z‖ : ℝ) : ℂ) := by
      have e := congrArg (starRingEnd ℂ) (hz hzB)
      simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal] at e
      rw [Complex.ofReal_div]
      field_simp
      field_simp at e
      linear_combination e
    rw [hq]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact div_pos (norm_pos_iff.2 hRz) (norm_pos_iff.2 hPz))
  refine ⟨c, hc, fun z hz => ?_⟩
  have := hcB z hz
  field_simp [hP0 z hz] at this
  rw [this, mul_comm]
