module

public import Thurston.Analysis.QCBridge
public import Thurston.Analysis.RoydenGlueing
public import LiZhongQC.Ch02.S13_Representation
public import TauCeti.Analysis.Complex.Wirtinger.Weyl

@[expose] public section

/-! # Conformality almost everywhere for planar quasiconformal maps

Planar tools for the Weyl descent step (D4–D5 of §2). Throughout, `f` is `K`-quasiconformal on an
open set in Li–Zhong's geometric sense (`LiZhongQC.IsKQC`), and `dzbar f z` is the classical
`∂_{z̄} f(z) = (f_x + i f_y)/2`, computed from `fderiv ℝ f z`. Almost-everywhere statements on a
set `s` that need not be measurable are written `∀ᵐ z, z ∈ s → P z`.

* **Weak = classical derivative** (`ae_eq_fderiv_of_isKQC`). Every Tau Ceti weak derivative of `f`
  agrees almost everywhere with `fderiv ℝ f` (Li–Zhong Theorems 9.3 and 9.5, uniqueness of weak
  derivatives).
* **Conformality a.e.** (`IsConformalAEOnPlane.ae_dzbar`): it gives `∂_{z̄} f = 0` almost
  everywhere on `Ω ∩ E`.
* **Holomorphic post-composition** (`dzbar_eq_zero_of_eventuallyEq_comp`) keeps `∂_{z̄} = 0`.
* **`A ∘ B⁻¹`** (`ae_dzbar_comp_invFunOn`): if `∂_{z̄} A = ∂_{z̄} B = 0` a.e. on `D ∩ E`, then
  `∂_{z̄}(A ∘ B⁻¹) = 0` a.e. on `B(D ∩ E)` (Li–Zhong's dilatation formula for `A ∘ B⁻¹`, positivity
  of the Jacobian, Lusin (N)).
* **Equal derivatives on the coincidence set** (`ae_fderiv_eq_of_isKQC`), from the Sobolev core of
  Royden's glueing lemma.
* **Weyl's lemma** (`differentiableOn_of_isKQC_of_ae_dzbar`): `∂_{z̄} f = 0` a.e. makes `f`
  holomorphic (Tau Ceti's Weyl lemma for `∂̄`).
-/

open MeasureTheory Filter Set Function Complex
open scoped Topology ComplexConjugate

namespace Thurston

open LiZhongQC

/-! ### Pointwise algebra -/

/-- At a point of real differentiability, the partials operator of the classical partials is the
derivative. -/
theorem partialsCLM_partialX_partialY {f : ℂ → ℂ} {z : ℂ} (hz : DifferentiableAt ℝ f z) :
    partialsCLM (partialX f) (partialY f) z = fderiv ℝ f z := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [partialsCLM_apply, partialX_eq_of_differentiableAt hz, partialY_eq_of_differentiableAt hz]
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul]

/-- A vanishing antilinear part of the derivative means `∂_{z̄} f = 0`. -/
theorem dzbar_eq_zero_of_complexAntilinearPart {f : ℂ → ℂ} {z : ℂ}
    (h : (fderiv ℝ f z).complexAntilinearPart = 0) : dzbar f z = 0 := by
  have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ => L 1) h
  simp only [ContinuousLinearMap.complexAntilinearPart_apply, zero_apply,
    smul_eq_mul, mul_one, Complex.real_smul] at h1
  unfold dzbar
  have h2 : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · norm_num at h
    · exact h
  rw [h2, zero_div]

/-- A complex-differentiable map has `∂_{z̄} = 0`. -/
theorem dzbar_eq_zero_of_differentiableAt {T : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ T w) :
    dzbar T w = 0 := by
  unfold dzbar
  rw [h.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have hI : fderiv ℂ T w I = I * fderiv ℂ T w 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hI]
  linear_combination (fderiv ℂ T w 1 / 2) * Complex.I_sq

/-- **Holomorphic post-composition** keeps `∂_{z̄} = 0`: if `A' = T ∘ A` near `z`, `T` is
holomorphic at `A z` and `A` is differentiable at `z` with `∂_{z̄} A(z) = 0`, then so is `A'`. -/
theorem dzbar_eq_zero_of_eventuallyEq_comp {T A A' : ℂ → ℂ} {z : ℂ} (heq : A' =ᶠ[𝓝 z] T ∘ A)
    (hT : DifferentiableAt ℂ T (A z)) (hA : DifferentiableAt ℝ A z) (h : dzbar A z = 0) :
    DifferentiableAt ℝ A' z ∧ dzbar A' z = 0 := by
  have hT' : DifferentiableAt ℝ T (A z) := hT.restrictScalars ℝ
  have hc : DifferentiableAt ℝ (T ∘ A) z := hT'.comp z hA
  refine ⟨hc.congr_of_eventuallyEq heq, ?_⟩
  have h1 : dzbar A' z = dzbar (T ∘ A) z := by
    unfold dzbar
    rw [heq.fderiv_eq]
  rw [h1, eq6_2_dzbar_comp hA hT', h, dzbar_eq_zero_of_differentiableAt hT]
  ring

/-! ### Weak and classical derivatives -/

/-- The Li–Zhong partials of a quasiconformal map form a Tau Ceti weak derivative. -/
theorem hasWeakFDerivOn_partials_of_isKQC {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hf : IsKQC f D K) :
    TauCeti.HasWeakFDerivOn volume ⟨D, hf.1⟩ f (partialsCLM (partialX f) (partialY f)) :=
  hasWeakFDerivOn_of_hasGenPartials hf.1 (by norm_num) (thm9_5_L2_derivatives hf).1

/-- **Weak = classical derivative.** Any weak derivative of a quasiconformal map agrees almost
everywhere with its classical derivative, which exists almost everywhere. -/
theorem ae_eq_fderiv_of_isKQC {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hf : IsKQC f D K)
    {P : ℂ → ℂ →L[ℝ] ℂ} (hP : TauCeti.HasWeakFDerivOn volume ⟨D, hf.1⟩ f P) :
    ∀ᵐ z ∂volume, z ∈ D → DifferentiableAt ℝ f z ∧ P z = fderiv ℝ f z := by
  have h1 : P =ᵐ[volume.restrict D] _ := hP.ae_eq (hasWeakFDerivOn_partials_of_isKQC hf)
  have h3 : ∀ᵐ z ∂volume.restrict D, DifferentiableAt ℝ f z ∧ P z = fderiv ℝ f z := by
    filter_upwards [h1, thm9_3_differentiable_ae hf] with z hz hd
    exact ⟨hd, hz.trans (partialsCLM_partialX_partialY hd)⟩
  exact ae_imp_of_ae_restrict h3

/-- **Conformality a.e.** in the weak sense gives `∂_{z̄} f = 0` a.e. on `Ω ∩ E` (`E` arbitrary). -/
theorem IsConformalAEOnPlane.ae_dzbar {Ω E : Set ℂ} {f : ℂ → ℂ} {K : ℝ} (hf : IsKQC f Ω K)
    (h : IsConformalAEOnPlane Ω E f) :
    ∀ᵐ z ∂volume, z ∈ Ω ∩ E → DifferentiableAt ℝ f z ∧ dzbar f z = 0 := by
  obtain ⟨hΩ, D, hD, hae⟩ := h
  filter_upwards [ae_eq_fderiv_of_isKQC hf hD, ae_imp_of_ae_restrict hae] with z h1 h2 hz
  obtain ⟨hd, he⟩ := h1 hz.1
  refine ⟨hd, dzbar_eq_zero_of_complexAntilinearPart ?_⟩
  rw [← he]
  exact h2 hz

/-! ### Composition with an inverse -/

/-- **`∂_{z̄}(A ∘ B⁻¹) = 0`.** If the quasiconformal maps `A`, `B` of `D` satisfy `∂_{z̄} = 0` almost
everywhere on `D ∩ E`, then `∂_{z̄}(A ∘ B⁻¹) = 0` almost everywhere on `B(D ∩ E)`. -/
theorem ae_dzbar_comp_invFunOn {A B : ℂ → ℂ} {D E : Set ℂ} {K₁ K₂ : ℝ}
    (hA : IsKQC A D K₁) (hB : IsKQC B D K₂)
    (hAE : ∀ᵐ z ∂volume, z ∈ D ∩ E → dzbar A z = 0)
    (hBE : ∀ᵐ z ∂volume, z ∈ D ∩ E → dzbar B z = 0) :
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
        ‖complexDilatation A z - complexDilatation B z‖) ∧ dzbar A z = 0 ∧ dzbar B z = 0 := by
    filter_upwards [ae_imp_of_ae_restrict (ab_comp_inv_dilatation hA hB), hAE, hBE]
      with z h1 h2 h3 hz
    exact ⟨h1 hz.1, h2 hz, h3 hz⟩
  rw [ae_iff] at hM hJ ⊢
  set M := {z | ¬(z ∈ D ∩ E → (‖complexDilatation φ (B z)‖ *
          ‖1 - conj (complexDilatation B z) * complexDilatation A z‖ =
        ‖complexDilatation A z - complexDilatation B z‖) ∧ dzbar A z = 0 ∧ dzbar B z = 0)}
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
  obtain ⟨heq, hA0, hB0⟩ := hP hzDE
  have hμA : complexDilatation A z = 0 := by rw [complexDilatation, hA0, zero_div]
  have hμB : complexDilatation B z = 0 := by rw [complexDilatation, hB0, zero_div]
  rw [hμA, hμB, map_zero, zero_mul, sub_zero, norm_one, mul_one, sub_zero, norm_zero,
    norm_eq_zero, complexDilatation, div_eq_zero_iff] at heq
  have hpos := hJw ⟨z, hzDE.1, rfl⟩
  rcases heq with h | h
  · exact hw0 h
  · rw [jacobian, h, norm_zero] at hpos
    nlinarith [sq_nonneg ‖dzbar φ (B z)‖]

/-! ### Equal derivatives on the coincidence set -/

/-- **Equal derivatives where two quasiconformal maps agree** (Royden's glueing lemma, Sobolev
core): `F'(z) = G'(z)` for almost every `z ∈ V` with `F z = G z`. -/
theorem ae_fderiv_eq_of_isKQC {F G : ℂ → ℂ} {V : Set ℂ} {K₁ K₂ : ℝ} (hF : IsKQC F V K₁)
    (hG : IsKQC G V K₂) :
    ∀ᵐ z ∂volume, z ∈ V → F z = G z → fderiv ℝ F z = fderiv ℝ G z := by
  have hV : IsOpen V := hF.1
  have hPF := hasWeakFDerivOn_partials_of_isKQC hF
  have hPG : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ G (partialsCLM (partialX G) (partialY G)) :=
    hasWeakFDerivOn_partials_of_isKQC hG
  have hu := hPF.sub hPG
  have hcont : ContinuousOn (F - G) V := hF.2.2.1.1.sub hG.2.2.1.1
  have hR := hasWeakFDerivOn_of_eq_zero_off hV hV subset_rfl hcont
    (fun x hx hx' => absurd hx hx') hu
    (hu.locallyIntegrableOn_deriv.congr (indicator_ae_eq_restrict hV.measurableSet.nullMeasurableSet).symm)
  have h1 := ae_imp_of_ae_restrict (hu.ae_eq hR)
  filter_upwards [h1, ae_eq_fderiv_of_isKQC hF hPF, ae_eq_fderiv_of_isKQC hG hPG]
    with z hR' h2 h3 hz hFG
  have h4 := hR' hz
  have hnot : z ∉ V ∩ (F - G) ⁻¹' {0}ᶜ := fun h =>
    h.2 (show (F - G) z ∈ ({0} : Set ℂ) by simp [hFG])
  rw [indicator_of_notMem hnot, Pi.sub_apply, sub_eq_zero] at h4
  rw [← (h2 hz).2, ← (h3 hz).2]
  exact h4

/-! ### Weyl's lemma -/

/-- **Weyl's lemma** for quasiconformal maps: `∂_{z̄} f = 0` almost everywhere makes `f`
holomorphic. -/
theorem differentiableOn_of_isKQC_of_ae_dzbar {F : ℂ → ℂ} {Ω : Set ℂ} {K : ℝ} (hF : IsKQC F Ω K)
    (h : ∀ᵐ z ∂volume, z ∈ Ω → dzbar F z = 0) : DifferentiableOn ℂ F Ω := by
  have hP := hasWeakFDerivOn_partials_of_isKQC hF
  have hW0 : TauCeti.HasWeakConjWirtingerDerivOn volume ⟨Ω, hF.1⟩ F 0 := by
    refine hP.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    refine (ae_restrict_iff' hF.1.measurableSet).2 ?_
    filter_upwards [ae_eq_fderiv_of_isKQC hF hP, h] with z h1 h2 hz
    rw [(h1 hz).2, Pi.zero_apply, smul_eq_mul, smul_eq_mul]
    have h3 := h2 hz
    unfold dzbar at h3
    linear_combination h3
  exact hW0.differentiableOn hF.2.2.1.1

end Thurston
