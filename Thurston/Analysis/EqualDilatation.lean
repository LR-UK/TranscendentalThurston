module

public import Thurston.Analysis.ConformalAE

@[expose] public section

/-! # Quasiconformal maps with the same complex dilatation

The planar core of the surface Beltrami problem (existence of the pullback `σX`, stage 2).

* `ae_dzbar_comp_invFunOn_of_dilatation_eq`: if the quasiconformal maps `A`, `B` of `D` have the
  same complex dilatation almost everywhere on `D ∩ E`, then `∂_{z̄}(A ∘ B⁻¹) = 0` almost everywhere
  on `B(D ∩ E)`.
* `differentiableOn_comp_invFunOn_of_dilatation_eq`: if they have the same dilatation almost
  everywhere on `D`, then `A ∘ B⁻¹` is holomorphic on `B(D)` (Weyl's lemma).

**Proof.** Li–Zhong's formula `|μ_{A∘B⁻¹}(B z)| · |1 - conj(μ_B) μ_A| = |μ_A - μ_B|`
(`ab_comp_inv_dilatation`) gives `μ_{A∘B⁻¹} = 0` at `B z`, since `|μ_B| < 1` where the Jacobian of
`B` is positive. Positivity of the Jacobian of `A ∘ B⁻¹` turns this into `∂_{z̄} = 0`, and Lusin (N)
for `B` transfers the null sets. This generalises `ae_dzbar_comp_invFunOn` (both dilatations
zero).
-/

open MeasureTheory Filter Set Function Complex
open scoped Topology ComplexConjugate

namespace Thurston

open LiZhongQC

/-- Where the Jacobian is positive, the complex dilatation has norm less than one. -/
theorem norm_complexDilatation_lt_one {B : ℂ → ℂ} {z : ℂ} (hJ : 0 < jacobian B z) :
    ‖complexDilatation B z‖ < 1 := by
  rw [jacobian] at hJ
  have hdz : 0 < ‖dz B z‖ := by
    by_contra h
    have h0 : ‖dz B z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at hJ
    nlinarith [sq_nonneg ‖dzbar B z‖]
  rw [complexDilatation, norm_div, div_lt_one hdz]
  nlinarith [norm_nonneg (dzbar B z), norm_nonneg (dz B z)]

/-- `1 - conj μ · μ ≠ 0` for `‖μ‖ < 1`. -/
theorem one_sub_conj_mul_self_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) : 1 - conj μ * μ ≠ 0 := by
  intro h
  have h1 : conj μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [h1, sub_eq_zero] at h
  have h2 : (‖μ‖ ^ 2 : ℝ) = 1 := by exact_mod_cast h.symm
  nlinarith [norm_nonneg μ]

/-- **`∂_{z̄}(A ∘ B⁻¹) = 0` for equal dilatations.** -/
theorem ae_dzbar_comp_invFunOn_of_dilatation_eq {A B : ℂ → ℂ} {D E : Set ℂ} {K₁ K₂ : ℝ}
    (hA : IsKQC A D K₁) (hB : IsKQC B D K₂)
    (hAB : ∀ᵐ z ∂volume, z ∈ D ∩ E → complexDilatation A z = complexDilatation B z) :
    ∀ᵐ w ∂volume, w ∈ B '' (D ∩ E) → dzbar (A ∘ invFunOn B D) w = 0 := by
  set φ := A ∘ invFunOn B D with hφdef
  have hφ : IsKQC φ (B '' D) (K₂ * K₁) := by
    refine thm7_1_comp (thm7_2_inv hB) hA ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact invFunOn_mem ⟨z, hz, rfl⟩
  have hJ := ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hφ)
  have hM : ∀ᵐ z ∂volume, z ∈ D ∩ E →
      (‖complexDilatation φ (B z)‖ *
          ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ =
        ‖complexDilatation A z - complexDilatation B z‖) ∧
        complexDilatation A z = complexDilatation B z ∧ 0 < jacobian B z := by
    filter_upwards [ae_imp_of_ae_restrict (ab_comp_inv_dilatation hA hB), hAB,
      ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hB)] with z h1 h2 h3 hz
    exact ⟨h1 hz.1, h2 hz, h3 hz.1⟩
  rw [ae_iff] at hM hJ ⊢
  set M := {z | ¬(z ∈ D ∩ E → (‖complexDilatation φ (B z)‖ *
          ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ =
        ‖complexDilatation A z - complexDilatation B z‖) ∧
        complexDilatation A z = complexDilatation B z ∧ 0 < jacobian B z)}
    with hMdef
  have hMD : M ⊆ D := fun z hz => (not_imp.1 hz).1.1
  have hBM : volume (B '' M) = 0 := thm9_6_cor1_null hB hMD hM
  refine measure_mono_null ?_ (measure_union_null hJ hBM)
  rintro w hw
  obtain ⟨hwDE, hw0⟩ := not_imp.1 hw
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hJw, hwM⟩ := hcon
  obtain ⟨z, hzDE, rfl⟩ := hwDE
  have hP : ¬ z ∈ M := fun h => hwM ⟨z, h, rfl⟩
  simp only [hMdef, mem_ofPred_eq, not_not] at hP
  obtain ⟨heq, hμ, hJB⟩ := hP hzDE
  have hne := one_sub_conj_mul_self_ne_zero (norm_complexDilatation_lt_one hJB)
  rw [hμ, sub_self, norm_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at heq
  rcases heq with h | h
  · rw [complexDilatation, div_eq_zero_iff] at h
    have hpos := hJw ⟨z, hzDE.1, rfl⟩
    rcases h with h | h
    · exact hw0 h
    · rw [jacobian, h, norm_zero] at hpos
      nlinarith [sq_nonneg ‖dzbar φ (B z)‖]
  · exact hne h

/-- **`A ∘ B⁻¹` is holomorphic for equal dilatations** on `D`. -/
theorem differentiableOn_comp_invFunOn_of_dilatation_eq {A B : ℂ → ℂ} {D : Set ℂ} {K₁ K₂ : ℝ}
    (hA : IsKQC A D K₁) (hB : IsKQC B D K₂)
    (hAB : ∀ᵐ z ∂volume, z ∈ D → complexDilatation A z = complexDilatation B z) :
    DifferentiableOn ℂ (A ∘ invFunOn B D) (B '' D) := by
  have hφ : IsKQC (A ∘ invFunOn B D) (B '' D) (K₂ * K₁) := by
    refine thm7_1_comp (thm7_2_inv hB) hA ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact invFunOn_mem ⟨z, hz, rfl⟩
  have h := ae_dzbar_comp_invFunOn_of_dilatation_eq (E := univ) hA hB
    (hAB.mono fun z hz hzD => hz hzD.1)
  rw [inter_univ] at h
  exact differentiableOn_of_isKQC_of_ae_dzbar hφ h

end Thurston
