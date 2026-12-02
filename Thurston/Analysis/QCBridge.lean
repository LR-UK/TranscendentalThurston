module

public import Thurston.Analysis.GenPartials
public import Thurston.Teichmuller.QC
public import LiZhongQC.Ch01.S10_AnalyticDefinition

@[expose] public section

/-! # Geometric quasiconformal maps are analytically quasiregular

Li–Zhong's §10 (`LiZhongQC.thm10_2_genHomeoSolution_of_isKQC`) shows that a `K`-quasiconformal
map in the geometric sense (`LiZhongQC.IsKQC`, via moduli of quadrilaterals) has `L²`
generalized partial derivatives `g = f'_x`, `h = f'_y`. Its complex dilatation `μ` then satisfies
`|μ| ≤ k = (K - 1)/(K + 1)` almost everywhere, with `∂̄f = μ ∂f` for the generalized derivatives
`∂f = (g - i h)/2`, `∂̄f = (g + i h)/2`.

By `hasWeakFDerivOn_of_hasGenPartials`, `v ↦ (Re v) g + (Im v) h` is a Tau Ceti weak derivative of `f`.
Its complex-linear and antilinear parts are multiplication by `∂f` and `v ↦ ∂̄f · v̄`. Hence every
geometric `K`-quasiconformal map is `k`-quasiregular in the analytic sense of
`Thurston.IsQuasiregularOn` (`isQuasiregularOn_of_isKQC`). This lets the project use Li–Zhong's
geometric definition (with composition and inversion, Theorems 7.1–7.2) together with the
weak-derivative formulation of conformality almost everywhere and Tau Ceti's Weyl lemma.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Thurston

theorem complexLinearPart_partialsCLM_apply (g h : ℂ → ℂ) (z v : ℂ) :
    (partialsCLM g h z).complexLinearPart v = LiZhongQC.genDz g h z * v := by
  simp only [ContinuousLinearMap.complexLinearPart_apply, partialsCLM_apply, Complex.real_smul,
    smul_eq_mul, LiZhongQC.genDz, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  conv_rhs => rw [← Complex.re_add_im v]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem complexAntilinearPart_partialsCLM_apply (g h : ℂ → ℂ) (z v : ℂ) :
    (partialsCLM g h z).complexAntilinearPart v =
      LiZhongQC.genDzbar g h z * (starRingEnd ℂ) v := by
  simp only [ContinuousLinearMap.complexAntilinearPart_apply, partialsCLM_apply,
    Complex.real_smul, smul_eq_mul, LiZhongQC.genDzbar, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_complexLinearPart_partialsCLM (g h : ℂ → ℂ) (z : ℂ) :
    ‖(partialsCLM g h z).complexLinearPart‖ = ‖LiZhongQC.genDz g h z‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [complexLinearPart_partialsCLM_apply, norm_mul]
  · have := (partialsCLM g h z).complexLinearPart.le_opNorm 1
    rwa [complexLinearPart_partialsCLM_apply, mul_one, norm_one, mul_one] at this

theorem norm_complexAntilinearPart_partialsCLM (g h : ℂ → ℂ) (z : ℂ) :
    ‖(partialsCLM g h z).complexAntilinearPart‖ = ‖LiZhongQC.genDzbar g h z‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [complexAntilinearPart_partialsCLM_apply, norm_mul, Complex.norm_conj]
  · have := (partialsCLM g h z).complexAntilinearPart.le_opNorm 1
    rwa [complexAntilinearPart_partialsCLM_apply, map_one, mul_one, norm_one, mul_one] at this

theorem norm_partialsCLM_le (g h : ℂ → ℂ) (z : ℂ) : ‖partialsCLM g h z‖ ≤ ‖g z‖ + ‖h z‖ := by
  have := norm_clm_le_apply_one_add_apply_I (partialsCLM g h z)
  rwa [partialsCLM_one, partialsCLM_I] at this

theorem aestronglyMeasurable_partialsCLM {g h : ℂ → ℂ} {μ : Measure ℂ}
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (partialsCLM g h) μ := by
  have hL1 := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous
  have hL2 := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous
  have := (hL1.comp_aestronglyMeasurable hg).add (hL2.comp_aestronglyMeasurable hh)
  convert this using 1
  ext z v
  simp [partialsCLM]

/-- **Geometric quasiconformal maps are analytically quasiregular.** A map that is
`K`-quasiconformal on `D` in Li–Zhong's geometric sense is `(K - 1)/(K + 1)`-quasiregular on `D` in
the weak-derivative sense of `Thurston.IsQuasiregularOn`. -/
theorem isQuasiregularOn_of_isKQC {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hf : LiZhongQC.IsKQC f D K) :
    IsQuasiregularOn ((K - 1) / (K + 1)) D f := by
  obtain ⟨hμ, hhom, g, h, hgp, hae⟩ := LiZhongQC.thm10_2_genHomeoSolution_of_isKQC hf
  have hD : IsOpen D := hf.1
  refine ⟨hD, hhom.1, partialsCLM g h,
    hasWeakFDerivOn_of_hasGenPartials hD (by norm_num) hgp, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff hD.isLocallyClosed]
    intro C hCD hC
    obtain ⟨hg2, hh2⟩ := hgp.1 C hCD hC
    have hgi := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
    have hhi := (memLp_two_iff_integrable_sq_norm hh2.aestronglyMeasurable).1 hh2
    refine Integrable.mono' ((hgi.add hhi).const_mul 2) ?_ (Eventually.of_forall fun z => ?_)
    · exact ((aestronglyMeasurable_partialsCLM hg2.aestronglyMeasurable hh2.aestronglyMeasurable).norm.pow 2)
    · have h1 := norm_partialsCLM_le g h z
      have h0 := norm_nonneg (partialsCLM g h z)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have h2 : ‖partialsCLM g h z‖ ^ 2 ≤ (‖g z‖ + ‖h z‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [sq_nonneg (‖g z‖ - ‖h z‖)]
  · filter_upwards [hae, hμ.2] with z hz hμz
    rw [norm_complexAntilinearPart_partialsCLM, norm_complexLinearPart_partialsCLM, hz,
      norm_mul]
    exact mul_le_mul_of_nonneg_right hμz (norm_nonneg _)

/-- The local expressions of a `K`-quasiconformal homeomorphism of surfaces are
`(K - 1)/(K + 1)`-quasiregular in the analytic sense. -/
theorem IsKQuasiconformal.isQuasiregularOn_localExpr {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y] {K : ℝ} {f : X ≃ₜ Y}
    (hf : IsKQuasiconformal K f) (x : X) :
    IsQuasiregularOn ((K - 1) / (K + 1)) (localDomain f x) (localExpr f x) :=
  isQuasiregularOn_of_isKQC (hf.2 x)

end Thurston
