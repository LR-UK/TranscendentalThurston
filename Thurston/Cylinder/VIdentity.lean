module

public import Thurston.Cylinder.CylinderLength
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section

/-! # The operator norm of the inverse stretch (ANSWER Q0004, step L4(d4))

On the regular locus `V`, the relative marking `Y → Y_t` is `unstretch t` in natural coordinates,
so the inverse marking is `unstretch (-t)`: `x + iy ↦ e^{-t} x + i e^t y`. For `t ≥ 0` its operator
norm is `e^t`. Composed with holomorphic maps on both sides (a chart `N` from natural coordinates,
and the stretched coordinate `g` of the conformal annulus embedding), the real derivative of
`N ∘ unstretch (-t) ∘ g` has operator norm `|N'| e^t |g'|`. With the density law in the chart, this
is the pullback of the manuscript's coefficient `e^t ρ` in the stretched chart.

* `unstretchCLM`, `norm_unstretch_neg_le`, `norm_unstretch_neg_I`.
* `norm_fderiv_comp_unstretch_neg`.
* On the exterior `E` (conformal a.e., ANSWER Q0004): a real derivative with vanishing complex-antilinear
  part is multiplication by `T 1`, so its operator norm is the conformal factor `|T 1|`
  (`apply_eq_mul_of_complexAntilinearPart_eq_zero`, `norm_eq_of_complexAntilinearPart_eq_zero`).
-/

open Set Filter Topology Complex

noncomputable section

namespace Thurston

/-- The affine stretch as a real linear map. -/
def unstretchLM (t : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun := unstretch t
  map_add' a b := by apply Complex.ext <;> simp <;> ring
  map_smul' c a := by apply Complex.ext <;> simp <;> ring

/-- The affine stretch as a real continuous linear map. -/
def unstretchCLM (t : ℝ) : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (unstretchLM t)

@[simp] theorem unstretchCLM_apply (t : ℝ) (v : ℂ) : unstretchCLM t v = unstretch t v := rfl

/-- For `t ≥ 0` the inverse stretch expands by at most `e^t`. -/
theorem norm_unstretch_neg_le {t : ℝ} (ht : 0 ≤ t) (v : ℂ) :
    ‖unstretch (-t) v‖ ≤ Real.exp t * ‖v‖ := by
  have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have h2 : Real.exp (-t) ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hpos.le h1 2
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg v.re)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, unstretch_re, unstretch_im, neg_neg]
  nlinarith [sq_nonneg v.re, sq_nonneg v.im, h3]

/-- The inverse stretch expands `i` by exactly `e^t`. -/
theorem norm_unstretch_neg_I (t : ℝ) : ‖unstretch (-t) I‖ = Real.exp t := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, unstretch_re, unstretch_im, neg_neg, I_re, I_im]
  simp [Real.sqrt_sq (Real.exp_pos t).le]

/-- **The operator norm on `V`.** If `N` and `g` are holomorphic with derivatives `n` and `g'`,
then the real derivative of `N ∘ unstretch (-t) ∘ g` at `z` has operator norm `|n| e^t |g'|`
(`t ≥ 0`). -/
theorem norm_fderiv_comp_unstretch_neg {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (g z))) (hg : HasDerivAt g g' z) :
    ‖fderiv ℝ (N ∘ unstretch (-t) ∘ g) z‖ = ‖n‖ * Real.exp t * ‖g'‖ := by
  set L := unstretchCLM (-t) with hL
  have hNf : HasFDerivAt N (ContinuousLinearMap.mul ℝ ℂ n) (unstretch (-t) (g z)) :=
    (hN.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hgf : HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ g') z :=
    (hg.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hLf : HasFDerivAt (unstretch (-t)) L (g z) := by
    have : (unstretch (-t)) = (L : ℂ → ℂ) := by funext v; simp [hL]
    rw [this]; exact L.hasFDerivAt
  set D := (ContinuousLinearMap.mul ℝ ℂ n).comp (L.comp (ContinuousLinearMap.mul ℝ ℂ g'))
    with hD
  have hDf : HasFDerivAt (N ∘ unstretch (-t) ∘ g) D z := hNf.comp z (hLf.comp z hgf)
  rw [hDf.fderiv]
  have hDv : ∀ v, ‖D v‖ = ‖n‖ * ‖unstretch (-t) (g' * v)‖ := fun v => by
    simp [hD, hL]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hDv]
    calc ‖n‖ * ‖unstretch (-t) (g' * v)‖ ≤ ‖n‖ * (Real.exp t * ‖g' * v‖) := by
          gcongr; exact norm_unstretch_neg_le ht _
      _ = ‖n‖ * Real.exp t * ‖g'‖ * ‖v‖ := by rw [norm_mul]; ring
  · by_cases hg0 : g' = 0
    · rw [hg0, norm_zero, mul_zero]; exact norm_nonneg _
    · have hv := D.le_opNorm (I / g')
      rw [hDv, mul_div_cancel₀ _ hg0, norm_unstretch_neg_I, norm_div, norm_I] at hv
      have hgpos : 0 < ‖g'‖ := norm_pos_iff.2 hg0
      calc ‖n‖ * Real.exp t * ‖g'‖ = (‖n‖ * Real.exp t) * ‖g'‖ := rfl
        _ ≤ (‖D‖ * (1 / ‖g'‖)) * ‖g'‖ := by gcongr
        _ = ‖D‖ := by field_simp



/-! ### Area factors (step L4(d6)) -/

/-- Multiplication by `c` has real determinant `|c|²`. -/
theorem det_mulCLM (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.sq_norm, Complex.normSq_apply]

/-- The affine stretch preserves area: real determinant `1`. -/
theorem det_unstretchCLM (t : ℝ) : LinearMap.det (unstretchCLM t : ℂ →ₗ[ℝ] ℂ) = 1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [← Real.exp_add]; simp

/-- **The area factor on `V`**: `‖D(N ∘ unstretch(-t) ∘ g)‖² = e^{2t} det D` (`t ≥ 0`). -/
theorem norm_sq_fderiv_comp_unstretch_neg {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (g z))) (hg : HasDerivAt g g' z) :
    ‖fderiv ℝ (N ∘ unstretch (-t) ∘ g) z‖ ^ 2 =
      Real.exp (2 * t) * LinearMap.det (fderiv ℝ (N ∘ unstretch (-t) ∘ g) z : ℂ →ₗ[ℝ] ℂ) := by
  set L := unstretchCLM (-t) with hL
  have hNf : HasFDerivAt N (ContinuousLinearMap.mul ℝ ℂ n) (unstretch (-t) (g z)) :=
    (hN.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hgf : HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ g') z :=
    (hg.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hLf : HasFDerivAt (unstretch (-t)) L (g z) := by
    have : (unstretch (-t)) = (L : ℂ → ℂ) := by funext v; simp [hL]
    rw [this]; exact L.hasFDerivAt
  have hDf := hNf.comp z (hLf.comp z hgf)
  rw [norm_fderiv_comp_unstretch_neg ht hN hg, hDf.fderiv]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, det_mulCLM, det_mulCLM, hL, det_unstretchCLM]
  rw [show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  ring

/-! ### The rotated convention: `unstretch t` (as in `exists_marked_stretch`) -/

/-- For `t ≥ 0` the stretch `unstretch t` expands by at most `e^t`. -/
theorem norm_unstretch_le {t : ℝ} (ht : 0 ≤ t) (v : ℂ) : ‖unstretch t v‖ ≤ Real.exp t * ‖v‖ := by
  have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have h2 : Real.exp (-t) ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hpos.le h1 2
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg v.im)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, unstretch_re, unstretch_im]
  nlinarith [sq_nonneg v.re, sq_nonneg v.im, h3]

/-- `unstretch t` expands `1` by exactly `e^t`. -/
theorem norm_unstretch_one (t : ℝ) : ‖unstretch t 1‖ = Real.exp t := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, unstretch_re, unstretch_im, one_re, one_im]
  simp [Real.sqrt_sq (Real.exp_pos t).le]

/-- **The operator norm on `V`, rotated convention**: `‖D(N ∘ unstretch t ∘ g)‖ = |n| e^t |g'|`. -/
theorem norm_fderiv_comp_unstretch {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' z : ℂ}
    (hN : HasDerivAt N n (unstretch t (g z))) (hg : HasDerivAt g g' z) :
    ‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ = ‖n‖ * Real.exp t * ‖g'‖ := by
  set L := unstretchCLM t with hL
  have hNf : HasFDerivAt N (ContinuousLinearMap.mul ℝ ℂ n) (unstretch t (g z)) :=
    (hN.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hgf : HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ g') z :=
    (hg.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hLf : HasFDerivAt (unstretch t) L (g z) := by
    have : (unstretch t) = (L : ℂ → ℂ) := by funext v; simp [hL]
    rw [this]; exact L.hasFDerivAt
  set D := (ContinuousLinearMap.mul ℝ ℂ n).comp (L.comp (ContinuousLinearMap.mul ℝ ℂ g'))
    with hD
  have hDf : HasFDerivAt (N ∘ unstretch t ∘ g) D z := hNf.comp z (hLf.comp z hgf)
  rw [hDf.fderiv]
  have hDv : ∀ v, ‖D v‖ = ‖n‖ * ‖unstretch t (g' * v)‖ := fun v => by
    simp [hD, hL]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hDv]
    calc ‖n‖ * ‖unstretch t (g' * v)‖ ≤ ‖n‖ * (Real.exp t * ‖g' * v‖) := by
          gcongr; exact norm_unstretch_le ht _
      _ = ‖n‖ * Real.exp t * ‖g'‖ * ‖v‖ := by rw [norm_mul]; ring
  · by_cases hg0 : g' = 0
    · rw [hg0, norm_zero, mul_zero]; exact norm_nonneg _
    · have hv := D.le_opNorm (1 / g')
      rw [hDv, mul_div_cancel₀ _ hg0, norm_unstretch_one, norm_div, norm_one] at hv
      have hgpos : 0 < ‖g'‖ := norm_pos_iff.2 hg0
      calc ‖n‖ * Real.exp t * ‖g'‖ = (‖n‖ * Real.exp t) * ‖g'‖ := rfl
        _ ≤ (‖D‖ * (1 / ‖g'‖)) * ‖g'‖ := by gcongr
        _ = ‖D‖ := by field_simp

/-- **The area factor on `V`, rotated convention**: `‖D(N ∘ unstretch t ∘ g)‖² = e^{2t} det D`. -/
theorem norm_sq_fderiv_comp_unstretch {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' z : ℂ}
    (hN : HasDerivAt N n (unstretch t (g z))) (hg : HasDerivAt g g' z) :
    ‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ ^ 2 =
      Real.exp (2 * t) * LinearMap.det (fderiv ℝ (N ∘ unstretch t ∘ g) z : ℂ →ₗ[ℝ] ℂ) := by
  set L := unstretchCLM t with hL
  have hNf : HasFDerivAt N (ContinuousLinearMap.mul ℝ ℂ n) (unstretch t (g z)) :=
    (hN.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hgf : HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ g') z :=
    (hg.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  have hLf : HasFDerivAt (unstretch t) L (g z) := by
    have : (unstretch t) = (L : ℂ → ℂ) := by funext v; simp [hL]
    rw [this]; exact L.hasFDerivAt
  have hDf := hNf.comp z (hLf.comp z hgf)
  rw [norm_fderiv_comp_unstretch ht hN hg, hDf.fderiv]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, det_mulCLM, det_mulCLM, hL, det_unstretchCLM]
  rw [show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  ring


/-- **The `V` area bound from a local stretch form**: if `Φ` agrees near `z` with
`N ∘ unstretch t ∘ g` for `N`, `g` holomorphic, then `Φ` is differentiable at `z` and
`‖DΦ‖² ≤ e^{2t} |det DΦ|` (the hypothesis of `lintegral_annulusCoeff_sq_le_pref` on `V`). -/
theorem norm_sq_fderiv_le_of_eventuallyEq_stretch {t : ℝ} (ht : 0 ≤ t) {Φ N g : ℂ → ℂ} {z : ℂ}
    (hΦ : Φ =ᶠ[nhds z] N ∘ unstretch t ∘ g) (hN : DifferentiableAt ℂ N (unstretch t (g z)))
    (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ Φ z ∧
      ‖fderiv ℝ Φ z‖ ^ 2 ≤ Real.exp (2 * t) * |(fderiv ℝ Φ z).det| := by
  have hL : DifferentiableAt ℝ (unstretch t) (g z) := by
    have : (unstretch t) = (unstretchCLM t : ℂ → ℂ) := by funext v; simp
    rw [this]; exact (unstretchCLM t).differentiableAt
  have hd : DifferentiableAt ℝ (N ∘ unstretch t ∘ g) z :=
    (hN.restrictScalars ℝ).comp z (hL.comp z (hg.restrictScalars ℝ))
  refine ⟨hd.congr_of_eventuallyEq hΦ, ?_⟩
  rw [hΦ.fderiv_eq]
  have h := norm_sq_fderiv_comp_unstretch ht hN.hasDerivAt hg.hasDerivAt
  rw [h]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le

/-- **The local stretch form by conjugation** (planar core of the `V` input). In charts, let `Φ` be
the expression of `R_k⁻¹ ∘ e`, `P` that of the composite `compMap^0` (strict derivative `P' ≠ 0`),
`E` that of `compMap^t ∘ e`, `Tinv` that of the downstairs `T⁻¹`, and `G`, `F` natural-coordinate
expressions with `Tinv ∘ G = F ∘ unstretch t` near `u₀` (`G' ≠ 0`). If `P ∘ Φ = Tinv ∘ E` near `z`
and `E z = G u₀`, then near `z`, `Φ = N ∘ unstretch t ∘ g` with `N = P⁻¹ ∘ F` and `g = G⁻¹ ∘ E`
holomorphic at the relevant points. -/
theorem exists_local_stretch_form {t : ℝ} {Φ P E Tinv G F : ℂ → ℂ} {z u₀ P' G' : ℂ}
    (hΦc : ContinuousAt Φ z) (hP : HasStrictDerivAt P P' (Φ z)) (hP' : P' ≠ 0)
    (hG : HasStrictDerivAt G G' u₀) (hG' : G' ≠ 0) (hE : DifferentiableAt ℂ E z)
    (hF : DifferentiableAt ℂ F (unstretch t u₀)) (hEz : E z = G u₀)
    (hR1 : P ∘ Φ =ᶠ[nhds z] Tinv ∘ E) (hR2 : Tinv ∘ G =ᶠ[nhds u₀] F ∘ unstretch t) :
    ∃ N g : ℂ → ℂ, Φ =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
      DifferentiableAt ℂ N (unstretch t (g z)) ∧ DifferentiableAt ℂ g z := by
  set Pinv := HasStrictDerivAt.localInverse P P' (Φ z) hP hP' with hPinv
  set Ginv := HasStrictDerivAt.localInverse G G' u₀ hG hG' with hGinv
  have hPi : HasStrictDerivAt Pinv P'⁻¹ (P (Φ z)) := hP.to_localInverse hP'
  have hGi : HasStrictDerivAt Ginv G'⁻¹ (G u₀) := hG.to_localInverse hG'
  have hEc : ContinuousAt E z := hE.continuousAt
  have hgz : Ginv (E z) = u₀ := by
    rw [hEz]; exact (hG.eventually_left_inverse hG').self_of_nhds
  have hgc : ContinuousAt (Ginv ∘ E) z := by
    have : ContinuousAt Ginv (E z) := by rw [hEz]; exact (HasStrictDerivAt.hasDerivAt hGi).continuousAt
    exact this.comp hEc
  have hgt : Tendsto (Ginv ∘ E) (nhds z) (nhds u₀) := by
    have := hgc.tendsto; rwa [Function.comp, hgz] at this
  -- the value identity `F (unstretch t u₀) = P (Φ z)`
  have hval : F (unstretch t u₀) = P (Φ z) := by
    have h1 : P (Φ z) = Tinv (E z) := hR1.self_of_nhds
    have h2 : Tinv (G u₀) = F (unstretch t u₀) := hR2.self_of_nhds
    rw [h1, hEz, h2]
  refine ⟨Pinv ∘ F, Ginv ∘ E, ?_, ?_, ?_⟩
  · have hEG : ∀ᶠ y in nhds z, G (Ginv (E y)) = E y := by
      have hr := hG.eventually_right_inverse hG'
      rw [← hEz] at hr
      exact hEc.eventually hr
    filter_upwards [hΦc.eventually (hP.eventually_left_inverse hP'), hR1, hEG,
      hgt.eventually hR2] with y h1 h2 h3 h4
    show Φ y = Pinv (F (unstretch t (Ginv (E y))))
    have h4' : Tinv (G (Ginv (E y))) = F (unstretch t (Ginv (E y))) := h4
    have h2' : P (Φ y) = Tinv (E y) := h2
    rw [← h4', h3, ← h2']
    exact h1.symm
  · show DifferentiableAt ℂ (Pinv ∘ F) (unstretch t (Ginv (E z)))
    rw [hgz]
    have hPd : DifferentiableAt ℂ Pinv (F (unstretch t u₀)) := by
      rw [hval]; exact (HasStrictDerivAt.hasDerivAt hPi).differentiableAt
    exact hPd.comp _ hF
  · have hGd : DifferentiableAt ℂ Ginv (E z) := by rw [hEz]; exact (HasStrictDerivAt.hasDerivAt hGi).differentiableAt
    exact hGd.comp z hE

/-- **Locally injective holomorphic maps have a nonzero strict derivative.** -/
theorem hasStrictDerivAt_deriv_ne_zero_of_injOn {P : ℂ → ℂ} {w : ℂ}
    (hd : ∀ᶠ v in nhds w, DifferentiableAt ℂ P v) (hinj : ∃ U ∈ nhds w, InjOn P U) :
    HasStrictDerivAt P (deriv P w) w ∧ deriv P w ≠ 0 := by
  have ha : AnalyticAt ℂ P w := analyticAt_iff_eventually_differentiableAt.2 hd
  exact ⟨ha.hasStrictDerivAt, (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).1 hinj⟩
/-! ### The length on `V` and the horizontal penalty (step L4(d7)) -/

theorem unstretch_unstretch_neg (t : ℝ) (v : ℂ) : unstretch t (unstretch (-t) v) = v := by
  apply Complex.ext <;> simp [unstretch_re, unstretch_im, ← mul_assoc, ← Real.exp_add]

/-- **The transferred length on `V`** (`eq:cylinder-length`): for the inverse marking
`N ∘ unstretch(-t) ∘ w` in natural coordinates and any direction `c`,
`‖D‖ |c| = |n| · stretchLen t τ`, where `τ = unstretch(-t)(w' c)` is the image direction in the
natural coordinate of `Y`. -/
theorem norm_fderiv_comp_unstretch_neg_mul {t : ℝ} (ht : 0 ≤ t) {N w : ℂ → ℂ} {n w' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (w z))) (hw : HasDerivAt w w' z) (c : ℂ) :
    ‖fderiv ℝ (N ∘ unstretch (-t) ∘ w) z‖ * ‖c‖ =
      ‖n‖ * stretchLen t (unstretch (-t) (w' * c)) := by
  rw [norm_fderiv_comp_unstretch_neg ht hN hw, stretchLen, unstretch_unstretch_neg, norm_mul]
  ring

/-- **The horizontal penalty on `V`**: `‖D‖ |c| ≥ |n| e^{2t} |Re τ|`. -/
theorem horizontal_penalty {t : ℝ} (ht : 0 ≤ t) {N w : ℂ → ℂ} {n w' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (w z))) (hw : HasDerivAt w w' z) (c : ℂ) :
    ‖n‖ * (Real.exp (2 * t) * |(unstretch (-t) (w' * c)).re|) ≤
      ‖fderiv ℝ (N ∘ unstretch (-t) ∘ w) z‖ * ‖c‖ := by
  rw [norm_fderiv_comp_unstretch_neg_mul ht hN hw]
  exact mul_le_mul_of_nonneg_left (exp_two_mul_abs_re_le_stretchLen t _) (norm_nonneg _)

/-- **Vertical directions keep their length**: if `τ` is vertical, `‖D‖ |c| = |n| |τ|`. -/
theorem vertical_length {t : ℝ} (ht : 0 ≤ t) {N w : ℂ → ℂ} {n w' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (w z))) (hw : HasDerivAt w w' z) {c : ℂ}
    (hv : (unstretch (-t) (w' * c)).re = 0) :
    ‖fderiv ℝ (N ∘ unstretch (-t) ∘ w) z‖ * ‖c‖ = ‖n‖ * ‖unstretch (-t) (w' * c)‖ := by
  rw [norm_fderiv_comp_unstretch_neg_mul ht hN hw, stretchLen_of_re_eq_zero t hv]

/-- **The transferred length dominates flat length on `V`**: `‖D‖ |c| ≥ |n| |τ|` (`t ≥ 0`), the
exact-constant comparison used in the cylinder (step L6(g)). -/
theorem norm_mul_ge_of_comp_unstretch_neg {t : ℝ} (ht : 0 ≤ t) {N w : ℂ → ℂ} {n w' z : ℂ}
    (hN : HasDerivAt N n (unstretch (-t) (w z))) (hw : HasDerivAt w w' z) (c : ℂ) :
    ‖n‖ * ‖unstretch (-t) (w' * c)‖ ≤ ‖fderiv ℝ (N ∘ unstretch (-t) ∘ w) z‖ * ‖c‖ := by
  rw [norm_fderiv_comp_unstretch_neg_mul ht hN hw]
  exact mul_le_mul_of_nonneg_left (norm_le_stretchLen ht _) (norm_nonneg _)
/-! ### The exterior `E`: conformal derivatives (step L4(d5)) -/

/-- A real-linear map of `ℂ` with vanishing complex-antilinear part is multiplication by `T 1`. -/
theorem apply_eq_mul_of_complexAntilinearPart_eq_zero {T : ℂ →L[ℝ] ℂ}
    (hT : T.complexAntilinearPart = 0) (v : ℂ) : T v = T 1 * v := by
  have hI : ∀ u : ℂ, T (I * u) = I * T u := fun u => by
    have h := congrArg (fun L => L u) hT
    simp only [ContinuousLinearMap.complexAntilinearPart_apply, smul_eq_mul,
      zero_apply] at h
    have h' : T u + I * T (I * u) = 0 := by
      rcases smul_eq_zero.1 h with h2 | h2
      · norm_num at h2
      · exact h2
    linear_combination (-I) * h' + T (I * u) * I_sq
  have hv : v = (v.re : ℂ) + (v.im : ℂ) * I := (re_add_im v).symm
  conv_lhs => rw [hv]
  rw [map_add, show (v.im : ℂ) * I = (v.im : ℝ) • (I * 1) by simp [mul_comm],
    show (v.re : ℂ) = (v.re : ℝ) • (1 : ℂ) by simp, map_smul, map_smul, hI]
  conv_rhs => rw [hv]
  simp only [real_smul]
  ring

/-- **The operator norm on `E`**: for a conformal real derivative it is the conformal factor. -/
theorem norm_eq_of_complexAntilinearPart_eq_zero {T : ℂ →L[ℝ] ℂ}
    (hT : T.complexAntilinearPart = 0) : ‖T‖ = ‖T 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) ?_
  · rw [apply_eq_mul_of_complexAntilinearPart_eq_zero hT v, norm_mul]
  · simpa using T.le_opNorm 1

/-- **The penalty in the rotated convention** (step L6(d) for the ray, whose local form is
`N ∘ unstretch t ∘ g`): `|n| e^{2t} |Im τ| ≤ ‖D‖ |c|`, `τ = unstretch t (g' c)` (the flat velocity in
the natural coordinate of `q`; in the rotated convention the penalised direction is `Im`). -/
theorem rotated_penalty {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' z : ℂ}
    (hN : HasDerivAt N n (unstretch t (g z))) (hg : HasDerivAt g g' z) (c : ℂ) :
    ‖n‖ * (Real.exp (2 * t) * |(unstretch t (g' * c)).im|) ≤
      ‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ * ‖c‖ := by
  rw [norm_fderiv_comp_unstretch ht hN hg, unstretch_im, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 : |(g' * c).im| ≤ ‖g'‖ * ‖c‖ := (abs_im_le_norm _).trans (norm_mul _ _).le
  have he : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  calc ‖n‖ * (Real.exp (2 * t) * (Real.exp (-t) * |(g' * c).im|))
      = ‖n‖ * Real.exp t * |(g' * c).im| := by rw [← mul_assoc (Real.exp (2 * t)), he]; ring
    _ ≤ ‖n‖ * Real.exp t * (‖g'‖ * ‖c‖) := by gcongr
    _ = ‖n‖ * Real.exp t * ‖g'‖ * ‖c‖ := by ring

/-- **The local stretch form with the derivative of `N`**: as `exists_local_stretch_form`, and moreover
`N` has derivative `P'⁻¹ F'` at `unstretch t (g z)` (where `F` has derivative `F'` at
`unstretch t u₀`), the naturality transfer through `N = P⁻¹ ∘ F` (step L6(d)). -/
theorem exists_local_stretch_form_deriv {t : ℝ} {Φ P E Tinv G F : ℂ → ℂ} {z u₀ P' G' F' : ℂ}
    (hΦc : ContinuousAt Φ z) (hP : HasStrictDerivAt P P' (Φ z)) (hP' : P' ≠ 0)
    (hG : HasStrictDerivAt G G' u₀) (hG' : G' ≠ 0) (hE : DifferentiableAt ℂ E z)
    (hF : HasDerivAt F F' (unstretch t u₀)) (hEz : E z = G u₀)
    (hR1 : P ∘ Φ =ᶠ[nhds z] Tinv ∘ E) (hR2 : Tinv ∘ G =ᶠ[nhds u₀] F ∘ unstretch t) :
    ∃ N g : ℂ → ℂ, Φ =ᶠ[nhds z] N ∘ unstretch t ∘ g ∧
      HasDerivAt N (P'⁻¹ * F') (unstretch t (g z)) ∧ DifferentiableAt ℂ g z ∧
      P ∘ Φ =ᶠ[nhds z] F ∘ unstretch t ∘ g ∧ g z = u₀ := by
  set Pinv := HasStrictDerivAt.localInverse P P' (Φ z) hP hP' with hPinv
  set Ginv := HasStrictDerivAt.localInverse G G' u₀ hG hG' with hGinv
  have hPi : HasStrictDerivAt Pinv P'⁻¹ (P (Φ z)) := hP.to_localInverse hP'
  have hGi : HasStrictDerivAt Ginv G'⁻¹ (G u₀) := hG.to_localInverse hG'
  have hEc : ContinuousAt E z := hE.continuousAt
  have hgz : Ginv (E z) = u₀ := by
    rw [hEz]; exact (hG.eventually_left_inverse hG').self_of_nhds
  have hgc : ContinuousAt (Ginv ∘ E) z := by
    have : ContinuousAt Ginv (E z) := by rw [hEz]; exact (HasStrictDerivAt.hasDerivAt hGi).continuousAt
    exact this.comp hEc
  have hgt : Tendsto (Ginv ∘ E) (nhds z) (nhds u₀) := by
    have := hgc.tendsto; rwa [Function.comp, hgz] at this
  have hval : F (unstretch t u₀) = P (Φ z) := by
    have h1 : P (Φ z) = Tinv (E z) := hR1.self_of_nhds
    have h2 : Tinv (G u₀) = F (unstretch t u₀) := hR2.self_of_nhds
    rw [h1, hEz, h2]
  have hEG : ∀ᶠ y in nhds z, G (Ginv (E y)) = E y := by
    have hr := hG.eventually_right_inverse hG'
    rw [← hEz] at hr
    exact hEc.eventually hr
  refine ⟨Pinv ∘ F, Ginv ∘ E, ?_, ?_, ?_, ?_, hgz⟩
  · have hEG : ∀ᶠ y in nhds z, G (Ginv (E y)) = E y := by
      have hr := hG.eventually_right_inverse hG'
      rw [← hEz] at hr
      exact hEc.eventually hr
    filter_upwards [hΦc.eventually (hP.eventually_left_inverse hP'), hR1, hEG,
      hgt.eventually hR2] with y h1 h2 h3 h4
    show Φ y = Pinv (F (unstretch t (Ginv (E y))))
    have h4' : Tinv (G (Ginv (E y))) = F (unstretch t (Ginv (E y))) := h4
    have h2' : P (Φ y) = Tinv (E y) := h2
    rw [← h4', h3, ← h2']
    exact h1.symm
  · show HasDerivAt (Pinv ∘ F) (P'⁻¹ * F') (unstretch t (Ginv (E z)))
    rw [hgz]
    have hPd : HasDerivAt Pinv P'⁻¹ (F (unstretch t u₀)) := by
      rw [hval]; exact HasStrictDerivAt.hasDerivAt hPi
    exact hPd.comp _ hF
  · have hGd : DifferentiableAt ℂ Ginv (E z) := by rw [hEz]; exact (HasStrictDerivAt.hasDerivAt hGi).differentiableAt
    exact hGd.comp z hE
  · filter_upwards [hR1, hEG, hgt.eventually hR2] with y h2 h3 h4
    show P (Φ y) = F (unstretch t (Ginv (E y)))
    have h4' : Tinv (G (Ginv (E y))) = F (unstretch t (Ginv (E y))) := h4
    have h2' : P (Φ y) = Tinv (E y) := h2
    rw [h3] at h4'
    rw [h2']; exact h4'
end Thurston
