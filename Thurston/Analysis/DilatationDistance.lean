module

public import Thurston.Analysis.EqualDilatation

@[expose] public section

/-! # Dilatation of `A ∘ B⁻¹` from the pseudo-hyperbolic distance of `μ_A`, `μ_B`

**Theorem** (`isKQC_comp_invFunOn_of_dilatation_dist`). Let `A`, `B` be quasiconformal on `D` with
`|μ_A - μ_B| ≤ k |1 - conj μ_B · μ_A|` almost everywhere on `D`, i.e. the pseudo-hyperbolic distance
of the two dilatations is at most `k < 1`. Then `A ∘ B⁻¹` is `(1 + k)/(1 - k)`-quasiconformal on
`B(D)`.

**Proof.** Li–Zhong's formula `|μ_{A∘B⁻¹}(B z)| |1 - conj μ_B μ_A| = |μ_A - μ_B|`
(`ab_comp_inv_dilatation`) gives `|μ_{A∘B⁻¹}| ≤ k` at `B z`. Here `|1 - conj μ_B μ_A| > 0`,
because both dilatations have modulus `< 1` where the Jacobians are positive. Lusin (N) for `B`
moves the null sets. Theorem 10.1 of Li–Zhong (`thm10_1_isKQC_iff`, ACL plus the a.e. dilatation
inequality) concludes.

This is the planar core of the nonexpansion of the pullback.
-/

open MeasureTheory Filter Set Function Complex
open scoped Topology ComplexConjugate

namespace Thurston

open LiZhongQC

theorem norm_one_sub_conj_mul_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    0 < ‖1 - conj b * a‖ := by
  have h1 : ‖conj b * a‖ < 1 := by
    rw [norm_mul, norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : 1 - ‖conj b * a‖ ≤ ‖1 - conj b * a‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj b * a)
    rwa [norm_one] at this
  linarith

/-- **`A ∘ B⁻¹` is `(1+k)/(1-k)`-quasiconformal.** -/
theorem isKQC_comp_invFunOn_of_dilatation_dist {A B : ℂ → ℂ} {D : Set ℂ} {K₁ K₂ k : ℝ}
    (hA : IsKQC A D K₁) (hB : IsKQC B D K₂) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ᵐ z ∂volume, z ∈ D → ‖complexDilatation A z - complexDilatation B z‖ ≤
      k * ‖1 - conj (complexDilatation B z) * complexDilatation A z‖) :
    IsKQC (A ∘ invFunOn B D) (B '' D) ((1 + k) / (1 - k)) := by
  set φ := A ∘ invFunOn B D with hφdef
  have hD : IsOpen D := hB.1
  have hφ : IsKQC φ (B '' D) (K₂ * K₁) := by
    refine thm7_1_comp (thm7_2_inv hB) hA ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact invFunOn_mem ⟨z, hz, rfl⟩
  have hBD : IsOpen (B '' D) := hφ.1
  have hK : (1 : ℝ) ≤ (1 + k) / (1 - k) := (one_le_div (by linarith)).2 (by linarith)
  have hhom : IsHomeomorphOnto φ (B '' D) (φ '' (B '' D)) := hφ.2.2.1
  refine (thm10_1_isKQC_iff hBD hK hhom).2 ⟨thm9_1_isACL hφ, ?_⟩
  -- the pointwise estimate at `B z`, then transfer of null sets
  have hJ := ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hφ)
  have hM : ∀ᵐ z ∂volume, z ∈ D →
      (‖complexDilatation φ (B z)‖ *
          ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ =
        ‖complexDilatation A z - complexDilatation B z‖) ∧
        ‖complexDilatation A z - complexDilatation B z‖ ≤
          k * ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ ∧
        0 < jacobian A z ∧ 0 < jacobian B z := by
    filter_upwards [ae_imp_of_ae_restrict (ab_comp_inv_dilatation hA hB), h,
      ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hA),
      ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hB)] with z h1 h2 h3 h4 hz
    exact ⟨h1 hz, h2 hz, h3 hz, h4 hz⟩
  rw [ae_restrict_iff' hBD.measurableSet]
  rw [ae_iff] at hM hJ ⊢
  set M := {z | ¬(z ∈ D → (‖complexDilatation φ (B z)‖ *
          ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ =
        ‖complexDilatation A z - complexDilatation B z‖) ∧
        ‖complexDilatation A z - complexDilatation B z‖ ≤
          k * ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ ∧
        0 < jacobian A z ∧ 0 < jacobian B z)} with hMdef
  have hMD : M ⊆ D := fun z hz => (not_imp.1 hz).1
  have hBM : volume (B '' M) = 0 := thm9_6_cor1_null hB hMD hM
  refine measure_mono_null ?_ (measure_union_null hJ hBM)
  rintro w hw
  obtain ⟨hwD, hw0⟩ := not_imp.1 hw
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hJw, hwM⟩ := hcon
  obtain ⟨z, hzD, rfl⟩ := hwD
  have hP : ¬ z ∈ M := fun hm => hwM ⟨z, hm, rfl⟩
  simp only [hMdef, mem_ofPred_eq, not_not] at hP
  obtain ⟨heq, hle, hJA, hJB⟩ := hP hzD
  have hpos := norm_one_sub_conj_mul_pos (norm_complexDilatation_lt_one hJA)
    (norm_complexDilatation_lt_one hJB)
  -- `|μ_φ(B z)| ≤ k`
  have hμ : ‖complexDilatation φ (B z)‖ ≤ k := by
    have h1 : ‖complexDilatation φ (B z)‖ *
        ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ ≤
        k * ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ := heq ▸ hle
    exact le_of_mul_le_mul_right h1 hpos
  have hJφ := hJw ⟨z, hzD, rfl⟩
  have hdz : 0 < ‖dz φ (B z)‖ := by
    by_contra hn
    have h0 : ‖dz φ (B z)‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
    rw [jacobian, h0] at hJφ
    nlinarith [sq_nonneg ‖dzbar φ (B z)‖]
  have hbar : ‖dzbar φ (B z)‖ ≤ k * ‖dz φ (B z)‖ := by
    have : ‖complexDilatation φ (B z)‖ = ‖dzbar φ (B z)‖ / ‖dz φ (B z)‖ := by
      rw [complexDilatation, norm_div]
    rw [this, div_le_iff₀ hdz] at hμ
    exact hμ
  apply hw0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg (dzbar φ (B z))]

/-- **Composition and pseudo-hyperbolic distance.** Where (6.8) applies,
`|μ_{C∘G} - μ_G| = |μ_C(G z)| · |1 - conj μ_G · μ_{C∘G}|`: post-composition with `C` moves the
dilatation by exactly `|μ_C|` in the pseudo-hyperbolic metric. -/
theorem norm_complexDilatation_comp_sub {G C : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (hC : DifferentiableAt ℝ C (G z)) (hGz : dz G z ≠ 0) (hCz : dz C (G z) ≠ 0)
    (hμG : ‖complexDilatation G z‖ < 1) (hμC : ‖complexDilatation C (G z)‖ < 1) :
    ‖complexDilatation (C ∘ G) z - complexDilatation G z‖ =
      ‖complexDilatation C (G z)‖ *
        ‖1 - conj (complexDilatation G z) * complexDilatation (C ∘ G) z‖ := by
  rw [eq6_8_complexDilatation_comp hG hC hGz hCz hμG hμC]
  set μ := complexDilatation G z
  set τ := conj (dz G z) / dz G z
  set a := complexDilatation C (G z) * τ with ha
  have hτ : ‖τ‖ = 1 := by
    rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hGz)]
  have hna : ‖a‖ = ‖complexDilatation C (G z)‖ := by rw [ha, norm_mul, hτ, mul_one]
  have hden : 1 + conj μ * complexDilatation C (G z) * τ ≠ 0 := by
    intro h0
    have h1 : conj μ * a = -1 := by rw [ha, ← mul_assoc]; linear_combination h0
    have h2 : ‖conj μ * a‖ < 1 := by
      rw [norm_mul, norm_conj, hna]
      nlinarith [norm_nonneg μ, norm_nonneg (complexDilatation C (G z))]
    rw [h1, norm_neg, norm_one] at h2
    exact lt_irrefl _ h2
  have hden' : 1 + conj μ * a ≠ 0 := by rwa [ha, ← mul_assoc]
  have hid : (μ + complexDilatation C (G z) * τ) / (1 + conj μ * complexDilatation C (G z) * τ) - μ
      = a * (1 - conj μ * ((μ + complexDilatation C (G z) * τ) /
          (1 + conj μ * complexDilatation C (G z) * τ))) := by
    rw [← ha, mul_assoc, ← ha]
    have hd2 : 1 + a * conj μ ≠ 0 := by rw [mul_comm]; exact hden'
    field_simp
    ring
  rw [hid, norm_mul, hna]

end Thurston
