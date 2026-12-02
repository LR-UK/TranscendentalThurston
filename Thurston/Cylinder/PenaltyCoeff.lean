module

public import Thurston.Cylinder.CircleSpeed
public import Thurston.Cylinder.VIdentity

@[expose] public section

/-! # The horizontal penalty for the annulus coefficient (step L6(d), pointwise)

If near `z` the preferred-chart expression of `F` has the ray's local form `N ∘ unstretch t ∘ g`,
the density dominates `ε ds₀` at `F z`, and `σ |N'| ≥ c₀` there (`σ |N'| = 1/qRatio` for a natural
`N`, bounded below on compact regular sets), then
`ε c₀ e^{2t} |Im (unstretch t (g' c))| ≤ ρ_A(z) |c|` (`rotated_penalty`).

* `penalty_le_annulusCoeff`; `liftQD_unit_of_ray`, `bgCoeff_mul_norm_eq_inv_qRatio`, `le_bgCoeff_mul_norm`
  (the input `σ |N'| ≥ c₀` from naturality); `penalty_flowCoord_le` (the penalty in a flow-box
  coordinate along a curve).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ψ : PartitionOfUnity Y Y}

/-- **The pointwise horizontal penalty for `ρ_A`.** -/
theorem penalty_le_annulusCoeff [IsManifold 𝓘(ℂ) ω Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : Y → ℂ → ℝ≥0∞} {F : ℂ → Y} {z : ℂ}
    {t : ℝ} (ht : 0 ≤ t) {N g : ℂ → ℂ} {n g' : ℂ}
    (hΦ : (fun z' => chartAt ℂ (F z) (F z')) =ᶠ[𝓝 z] N ∘ unstretch t ∘ g)
    (hN : HasDerivAt N n (unstretch t (g z))) (hg : HasDerivAt g g' z) {ε c₀ : ℝ} (hε : 0 ≤ ε)
    (hρ : ENNReal.ofReal ε * bgDensity ψ (F z) (chartAt ℂ (F z) (F z)) ≤
      ρ (F z) (chartAt ℂ (F z) (F z)))
    (hσn : c₀ ≤ bgCoeff ψ (F z) (chartAt ℂ (F z) (F z)) * ‖n‖) (c : ℂ) :
    ENNReal.ofReal (ε * c₀ * (Real.exp (2 * t) * |(unstretch t (g' * c)).im|)) ≤
      annulusCoeff ρ F z * ‖c‖ₑ := by
  have ht' : chartAt ℂ (F z) (F z) ∈ (chartAt ℂ (F z)).target :=
    (chartAt ℂ (F z)).map_source (mem_chart_source ℂ (F z))
  have hσ : bgDensity ψ (F z) (chartAt ℂ (F z) (F z)) =
      ENNReal.ofReal (bgCoeff ψ (F z) (chartAt ℂ (F z) (F z))) := indicator_of_mem ht' _
  set σ := bgCoeff ψ (F z) (chartAt ℂ (F z) (F z)) with hσdef
  have hσ0 : 0 ≤ σ := (bgCoeff_pos hψ _ ht').le
  set X := Real.exp (2 * t) * |(unstretch t (g' * c)).im| with hX
  have hX0 : 0 ≤ X := by positivity
  have hD := rotated_penalty ht hN hg c
  unfold annulusCoeff
  rw [hΦ.fderiv_eq]
  set D := ‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ with hDdef
  calc ENNReal.ofReal (ε * c₀ * X) ≤ ENNReal.ofReal (ε * σ * (D * ‖c‖)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ε * c₀ * X ≤ ε * (σ * ‖n‖) * X := by gcongr
          _ = ε * σ * (‖n‖ * X) := by ring
          _ ≤ ε * σ * (D * ‖c‖) := by gcongr
    _ = ENNReal.ofReal ε * ENNReal.ofReal σ * (‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ₑ * ‖c‖ₑ) := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul (mul_nonneg hε hσ0)]
    _ ≤ ρ (F z) (chartAt ℂ (F z) (F z)) * ‖fderiv ℝ (N ∘ unstretch t ∘ g) z‖ₑ * ‖c‖ₑ := by
        rw [mul_assoc (ρ _ _)]
        gcongr
        rw [← hσ]; exact hρ


/-- **The unit identity for the lifted coefficient** from the ray's data (L6(d)(i')): if
`|q~| = |q_p| |P'|²`, `|q_p| |w|² = 1` and `P' ≠ 0`, then `|q~| |P'⁻¹ w|² = 1`. -/
theorem liftQD_unit_of_ray {Q Qp P' w : ℂ} (hQ : ‖Q‖ = ‖Qp‖ * ‖P'‖ ^ 2) (hw : ‖Qp‖ * ‖w‖ ^ 2 = 1)
    (hP' : P' ≠ 0) : ‖Q‖ * ‖P'⁻¹ * w‖ ^ 2 = 1 := by
  have hn : ‖P'‖ ≠ 0 := norm_ne_zero_iff.2 hP'
  rw [hQ, norm_mul, norm_inv, ← hw]
  field_simp

/-- **`σ |N'| = 1/qRatio`** for a natural `N` (`|q| |N'|² = 1` at the point). -/
theorem bgCoeff_mul_norm_eq_inv_qRatio [IsManifold 𝓘(ℂ) ω Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {q : Y → ℂ → ℂ} {y : Y} {n : ℂ}
    (hn : ‖q y (chartAt ℂ y y)‖ * ‖n‖ ^ 2 = 1) :
    bgCoeff ψ y (chartAt ℂ y y) * ‖n‖ = (qRatio ψ q y)⁻¹ := by
  have ht : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source (mem_chart_source ℂ y)
  have hσ : 0 < bgCoeff ψ y (chartAt ℂ y y) := bgCoeff_pos hψ y ht
  have hsq : Real.sqrt ‖q y (chartAt ℂ y y)‖ * ‖n‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg n), ← Real.sqrt_mul (norm_nonneg _), hn, Real.sqrt_one]
  have hs0 : Real.sqrt ‖q y (chartAt ℂ y y)‖ ≠ 0 := by
    intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  unfold qRatio
  rw [inv_div]
  field_simp
  linear_combination hsq

/-- Consequently `σ |N'| ≥ c₀` wherever `qRatio ≤ 1/c₀` (compact regular sets). -/
theorem le_bgCoeff_mul_norm [IsManifold 𝓘(ℂ) ω Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {q : Y → ℂ → ℂ} {y : Y} {n : ℂ}
    (hn : ‖q y (chartAt ℂ y y)‖ * ‖n‖ ^ 2 = 1) {C : ℝ} (hq : qRatio ψ q y ≤ C) :
    C⁻¹ ≤ bgCoeff ψ y (chartAt ℂ y y) * ‖n‖ := by
  rw [bgCoeff_mul_norm_eq_inv_qRatio hψ hn]
  have hpos : 0 < qRatio ψ q y := by
    have h := bgCoeff_mul_norm_eq_inv_qRatio hψ hn
    have ht : chartAt ℂ y y ∈ (chartAt ℂ y).target :=
      (chartAt ℂ y).map_source (mem_chart_source ℂ y)
    have hσ : 0 < bgCoeff ψ y (chartAt ℂ y y) := bgCoeff_pos hψ y ht
    have hn0 : ‖n‖ ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn
    have : 0 < bgCoeff ψ y (chartAt ℂ y y) * ‖n‖ :=
      mul_pos hσ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0))
    rw [h] at this
    exact inv_pos.1 this
  exact inv_anti₀ hpos hq

/-- **The penalty in a flow-box coordinate along a curve** (L6(e), `δ_n`): if near `c r` the
flow-box coordinate read through `F` is `Zc = σ · unstretch t ∘ g + κ` (`σ = ±1`, from
`natural_eq_sign_add`), then `ε c₀ e^{2t} |Im (Zc ∘ c)'(r)| ≤ ρ_A(c r) |c'(r)|`. -/
theorem penalty_flowCoord_le [IsManifold 𝓘(ℂ) ω Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {ρ : Y → ℂ → ℝ≥0∞} {F : ℂ → Y}
    {c : ℝ → ℂ} {r : ℝ} {c' : ℂ} (hc : HasDerivAt c c' r) {t : ℝ} (ht : 0 ≤ t)
    {N g : ℂ → ℂ} {n g' : ℂ}
    (hΦ : (fun z' => chartAt ℂ (F (c r)) (F z')) =ᶠ[𝓝 (c r)] N ∘ unstretch t ∘ g)
    (hN : HasDerivAt N n (unstretch t (g (c r)))) (hg : HasDerivAt g g' (c r)) {ε c₀ : ℝ}
    (hε : 0 ≤ ε)
    (hρ : ENNReal.ofReal ε * bgDensity ψ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))) ≤
      ρ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))))
    (hσn : c₀ ≤ bgCoeff ψ (F (c r)) (chartAt ℂ (F (c r)) (F (c r))) * ‖n‖)
    {Zc : ℂ → ℂ} {σ κ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hZ : ∀ᶠ z' in 𝓝 (c r), Zc z' = σ * unstretch t (g z') + κ) :
    ENNReal.ofReal (ε * c₀ * (Real.exp (2 * t) * |(deriv (Zc ∘ c) r).im|)) ≤
      annulusCoeff ρ F (c r) * ‖c'‖ₑ := by
  -- the derivative of `σ U_t(g(c ·)) + κ`
  have hgc : HasDerivAt (fun r' => g (c r')) (g' * c') r := HasDerivAt.comp r hg hc
  have hU : HasDerivAt (fun r' => unstretch t (g (c r'))) (unstretch t (g' * c')) r :=
    (unstretchCLM t).hasFDerivAt.comp_hasDerivAt r hgc
  have hfull : HasDerivAt (fun r' => σ * unstretch t (g (c r')) + κ)
      (σ * unstretch t (g' * c')) r := (hU.const_mul σ).add_const κ
  have hev : Zc ∘ c =ᶠ[𝓝 r] fun r' => σ * unstretch t (g (c r')) + κ :=
    hc.continuousAt.tendsto.eventually hZ
  rw [hev.deriv_eq, hfull.deriv]
  have him : |(σ * unstretch t (g' * c')).im| = |(unstretch t (g' * c')).im| := by
    rcases hσ with rfl | rfl <;> simp
  rw [him]
  exact penalty_le_annulusCoeff hψ ht hΦ hN hg hε hρ hσn c'
end Thurston
