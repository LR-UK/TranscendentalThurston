module

public import Thurston.Analysis.EqualDilatation
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section

/-! # Holomorphic transitions between local Beltrami solutions

The planar heart of the atlas for the surface Beltrami problem (`docs/STAGE2-EXISTENCE.md`,
step 4).

* `ae_comp_of_isKQC`: an almost-everywhere property on `τ(D)` pulls back to an almost-everywhere
  property on `D` through a quasiconformal `τ` (Lusin (N) for `τ⁻¹`).
* `differentiableOn_comp_conformal_comp_invFunOn`: let `w₁` be quasiconformal on `D`, `w₂`
  quasiconformal on an open `D₂ ⊇ τ(D)`, and `τ` conformal and injective on `D`. If
  `μ_{w₁} = (μ_{w₂} ∘ τ) · conj τ' / τ'` almost everywhere on `D`, then `w₂ ∘ τ ∘ w₁⁻¹` is
  holomorphic on `w₁(D)`.

**Proof.** `A = w₂ ∘ τ` is quasiconformal on `D`. Its dilatation is `(μ_{w₂} ∘ τ) · conj τ'/τ'`
wherever `w₂` is real-differentiable at `τ u` (Li–Zhong §6.5,
`complexDilatation_comp_conformal_right`), which holds for almost every `u ∈ D` by the pullback
lemma. Then `A ∘ w₁⁻¹` is holomorphic by `differentiableOn_comp_invFunOn_of_dilatation_eq`.
-/

open MeasureTheory Filter Set Function Complex
open scoped Topology ComplexConjugate

namespace Thurston

open LiZhongQC

/-- **Pulling back an almost-everywhere property through a quasiconformal map.** -/
theorem ae_comp_of_isKQC {τ : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hτ : IsKQC τ D K) {p : ℂ → Prop}
    (h : ∀ᵐ w ∂volume, w ∈ τ '' D → p w) : ∀ᵐ u ∂volume, u ∈ D → p (τ u) := by
  rw [ae_iff] at h ⊢
  set M := {u | ¬(u ∈ D → p (τ u))} with hMdef
  have hMD : M ⊆ D := fun u hu => (not_imp.1 hu).1
  have hτM : volume (τ '' M) = 0 := by
    refine measure_mono_null ?_ h
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨huD, hpu⟩ := not_imp.1 hu
    exact not_imp.2 ⟨mem_image_of_mem τ huD, hpu⟩
  have hinv := thm9_6_cor1_null (thm7_2_inv hτ) (image_mono hMD) hτM
  have hleft : LeftInvOn (invFunOn τ D) τ D := hτ.2.2.1.2.1.leftInvOn_invFunOn
  refine measure_mono_null ?_ hinv
  intro u hu
  exact ⟨τ u, mem_image_of_mem τ hu, hleft (hMD hu)⟩

/-- A conformal injective map followed by a quasiconformal one is quasiconformal. -/
theorem isKQC_comp_conformal {w τ : ℂ → ℂ} {D D₂ : Set ℂ} {K : ℝ} (hD : IsOpen D)
    (hτ : DifferentiableOn ℂ τ D) (hτi : InjOn τ D) (hτD : τ '' D ⊆ D₂) (hw : IsKQC w D₂ K) :
    IsKQC (w ∘ τ) D K := by
  have h1 : IsKQC τ D 1 := isKQC_one_of_conformal hD ⟨hτ, hτi, rfl⟩
  simpa using thm7_1_comp h1 hw hτD

/-- **Holomorphic transitions.** -/
theorem differentiableOn_comp_conformal_comp_invFunOn {w₁ w₂ τ : ℂ → ℂ} {D D₂ : Set ℂ}
    {K₁ K₂ : ℝ} (hw₁ : IsKQC w₁ D K₁) (hw₂ : IsKQC w₂ D₂ K₂) (hτ : DifferentiableOn ℂ τ D)
    (hτi : InjOn τ D) (hτD : τ '' D ⊆ D₂)
    (hμ : ∀ᵐ u ∂volume, u ∈ D →
      complexDilatation w₁ u = complexDilatation w₂ (τ u) * (conj (deriv τ u) / deriv τ u)) :
    DifferentiableOn ℂ (w₂ ∘ τ ∘ invFunOn w₁ D) (w₁ '' D) := by
  have hD : IsOpen D := hw₁.1
  have hA : IsKQC (w₂ ∘ τ) D K₂ := isKQC_comp_conformal hD hτ hτi hτD hw₂
  have hτ1 : IsKQC τ D 1 := isKQC_one_of_conformal hD ⟨hτ, hτi, rfl⟩
  -- `w₂` is real-differentiable at `τ u` for almost every `u ∈ D`
  have hdiff : ∀ᵐ u ∂volume, u ∈ D → DifferentiableAt ℝ w₂ (τ u) := by
    refine ae_comp_of_isKQC hτ1 ?_
    filter_upwards [ae_imp_of_ae_restrict (thm9_3_differentiable_ae hw₂)] with w hw hwD
    obtain ⟨u, hu, rfl⟩ := hwD
    exact hw (hτD ⟨u, hu, rfl⟩)
  have hAB : ∀ᵐ u ∂volume, u ∈ D →
      complexDilatation (w₂ ∘ τ) u = complexDilatation w₁ u := by
    filter_upwards [hdiff, hμ] with u h1 h2 hu
    rw [complexDilatation_comp_conformal_right (hτ.differentiableAt (hD.mem_nhds hu))
      (f := τ) ?_ (h1 hu), h2 hu]
    exact TauCeti.deriv_ne_zero_of_injOn hτ hD hτi hu
  have := differentiableOn_comp_invFunOn_of_dilatation_eq hA hw₁ hAB
  simpa [Function.comp_def] using this

end Thurston
