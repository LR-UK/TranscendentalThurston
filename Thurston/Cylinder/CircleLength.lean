module

public import Thurston.Cylinder.ChartChord
public import Thurston.Cylinder.CircleChartAC
public import Thurston.Cylinder.CircleSpeed
public import Thurston.Analysis.PolarNull
public import Thurston.Cylinder.AnnulusQC

@[expose] public section

/-! # Weighted length of almost every testing circle (Q0002 step L4(d), circle bound)

Let `F` map the annulus `r₁ < |z| < r₂` continuously into a Riemann surface `M` with Riemannian
path metric, with quasiconformal chart expressions, differentiable at almost every point. Then for
almost every `s ∈ (log r₁, log r₂)`, the circle `Γ_s(θ) = F(e^{s+iθ})` satisfies
`wLength w Γ_s ≤ C e^s ∫_{(-π,π)} w(Γ_s) ‖DF‖_{ds₀}`.

**Proof.** `ae_locAC_circle` (local absolute continuity in charts) and `wLength_le_of_locAC` give
`wLength ≤ C ∫ w(Γ_s) ds₀(Γ_s')`. The non-differentiability set is null, so it misses almost every
point of almost every circle (`ae_logCircle_notMem_of_null`); there `circle_speed_le` gives
`ds₀(Γ_s') ≤ e^s ‖DF‖_{ds₀}`.

* `circle_wLength_le`.
-/

open Set Complex MeasureTheory LiZhongQC Filter Bundle
open scoped ENNReal Manifold ContDiff Real

noncomputable section

namespace Thurston

instance fact_neg_pi_le_pi : Fact ((-π : ℝ) ≤ π) := ⟨by linarith [Real.pi_pos]⟩

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M]

/-- **Weighted length of almost every testing circle.** -/
theorem circle_wLength_le {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    (w : M → ℝ≥0∞) {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hAC : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), ∀ θ₀ : ℝ,
      ∃ (x : M) (c d : ℝ), c < θ₀ ∧ θ₀ < d ∧
        (∀ θ ∈ Icc c d, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ : ℝ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I))))
          c d)
    (hdiff : ∀ᵐ z ∂(volume.restrict (annulus r₁ r₂)),
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ hΓ : Continuous (fun θ : ℝ => F (exp ((s : ℂ) + (θ : ℂ) * I))),
        wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, w (F (exp ((s : ℂ) + (θ : ℂ) * I))) *
              ENNReal.ofReal (bgDerivNorm ψ F (exp ((s : ℂ) + (θ : ℂ) * I)))) := by
  set N := {z : ℂ | ¬ DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z} ∩
    annulus r₁ r₂ with hNdef
  have hN : volume N = 0 := by
    rw [ae_iff, Measure.restrict_apply' (isOpen_annulus r₁ r₂).measurableSet] at hdiff
    exact hdiff
  filter_upwards [hAC, ae_logCircle_notMem_of_null h0 h12 hN,
    ae_restrict_mem measurableSet_Ioo] with s hAC hNs hsI hΓ
  have hann : ∀ θ : ℝ, exp ((s : ℂ) + (θ : ℂ) * I) ∈ annulus r₁ r₂ := fun θ => by
    show r₁ < ‖exp ((s : ℂ) + (θ : ℂ) * I)‖ ∧ ‖exp ((s : ℂ) + (θ : ℂ) * I)‖ < r₂
    rw [norm_exp]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero]
    constructor
    · rw [← Real.exp_log h0]; exact Real.exp_lt_exp.2 hsI.1
    · rw [← Real.exp_log (h0.trans h12)]; exact Real.exp_lt_exp.2 hsI.2
  calc wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π))
      ≤ ENNReal.ofReal C * ∫⁻ θ in Icc (-π) π, w (F (exp ((s : ℂ) + (θ : ℂ) * I))) *
          (ENNReal.ofReal (bgCoeff ψ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
            (chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F (exp ((s : ℂ) + (θ : ℂ) * I))))) *
          ‖deriv (fun θ' : ℝ => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
            (F (exp ((s : ℂ) + (θ' : ℂ) * I)))) θ‖ₑ) :=
        wLength_le_of_locAC hψ hC0 hC w hΓ fun θ₀ _ => hAC θ₀
    _ = ENNReal.ofReal C * ∫⁻ θ in Ioo (-π) π, w (F (exp ((s : ℂ) + (θ : ℂ) * I))) *
          (ENNReal.ofReal (bgCoeff ψ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
            (chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F (exp ((s : ℂ) + (θ : ℂ) * I))))) *
          ‖deriv (fun θ' : ℝ => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
            (F (exp ((s : ℂ) + (θ' : ℂ) * I)))) θ‖ₑ) := by
        rw [setLIntegral_congr Ioo_ae_eq_Icc]
    _ ≤ ENNReal.ofReal C * ∫⁻ θ in Ioo (-π) π, w (F (exp ((s : ℂ) + (θ : ℂ) * I))) *
          (ENNReal.ofReal (Real.exp s) *
            ENNReal.ofReal (bgDerivNorm ψ F (exp ((s : ℂ) + (θ : ℂ) * I)))) := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [hNs] with θ hθ
        have hd : DifferentiableAt ℝ (fun z' => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F z'))
            (exp ((s : ℂ) + (θ : ℂ) * I)) := by
          by_contra hnd
          exact hθ ⟨hnd, hann θ⟩
        exact mul_le_mul' le_rfl (circle_speed_le hψ hd)
    _ = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
          ∫⁻ θ in Ioo (-π) π, w (F (exp ((s : ℂ) + (θ : ℂ) * I))) *
            ENNReal.ofReal (bgDerivNorm ψ F (exp ((s : ℂ) + (θ : ℂ) * I)))) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext θ
        ring


/-- **Weighted length of almost every testing circle, against the annulus coefficient** (ANSWER
Q0004): with `w σ ≤ ρ`, `wLength w Γ_s ≤ C e^s ∫_{(-π,π)} ρ_A(e^{s+iθ})` for a.e. `s`. -/
theorem circle_wLength_le_annulusCoeff {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {w : M → ℝ≥0∞} {ρ : M → ℂ → ℝ≥0∞}
    (hdom : ∀ (y : M) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z)
    {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hAC : ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), ∀ θ₀ : ℝ,
      ∃ (x : M) (c d : ℝ), c < θ₀ ∧ θ₀ < d ∧
        (∀ θ ∈ Icc c d, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ : ℝ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I))))
          c d)
    (hdiff : ∀ᵐ z ∂(volume.restrict (annulus r₁ r₂)),
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ hΓ : Continuous (fun θ : ℝ => F (exp ((s : ℂ) + (θ : ℂ) * I))),
        wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ F (exp ((s : ℂ) + (θ : ℂ) * I))) := by
  filter_upwards [circle_wLength_le hψ hC0 hC w h0 h12 hAC hdiff] with s hs hΓ
  refine (hs hΓ).trans ?_
  gcongr with θ
  exact mul_bgDerivNorm_le_annulusCoeff hψ hdom F _

/-- **The circle bound for a map with quasiconformal chart expressions** (differentiability a.e. in
preferred charts discharged by `ae_differentiableAt_prefChart`). -/
theorem circle_wLength_le_annulusCoeff' {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {w : M → ℝ≥0∞} {ρ : M → ℂ → ℝ≥0∞}
    (hdom : ∀ (y : M) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z)
    {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hF : ContinuousOn F (annulus r₁ r₂))
    (hqc : ∀ x : M, ∃ K : ℝ, IsKQC (fun z => chartAt ℂ x (F z))
      (annulus r₁ r₂ ∩ F ⁻¹' (chartAt ℂ x).source) K) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ hΓ : Continuous (fun θ : ℝ => F (exp ((s : ℂ) + (θ : ℂ) * I))),
        wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ F (exp ((s : ℂ) + (θ : ℂ) * I))) :=
  circle_wLength_le_annulusCoeff hψ hC0 hC hdom h0 h12 (ae_locAC_circle h0 h12 hF hqc)
    (ae_differentiableAt_prefChart (isOpen_annulus r₁ r₂) hF hqc)

/-- **The circle bound from the local hypothesis**: near each point `z` of the annulus, the
expression of `F` in the preferred chart at `F z` is quasiconformal on an open neighbourhood. -/
theorem circle_wLength_le_annulusCoeff_loc {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {w : M → ℝ≥0∞} {ρ : M → ℂ → ℝ≥0∞}
    (hdom : ∀ (y : M) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z)
    {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hloc : ∀ z ∈ annulus r₁ r₂, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
      N ⊆ F ⁻¹' (chartAt ℂ (F z)).source ∧
      ∃ K : ℝ, IsKQC (fun z' => chartAt ℂ (F z) (F z')) N K) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ hΓ : Continuous (fun θ : ℝ => F (exp ((s : ℂ) + (θ : ℂ) * I))),
        wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ F (exp ((s : ℂ) + (θ : ℂ) * I))) :=
  circle_wLength_le_annulusCoeff hψ hC0 hC hdom h0 h12 (ae_locAC_circle_loc h0 h12 hloc)
    (ae_differentiableAt_prefChart_loc hloc)

/-- **The circle bound for an inverse-marked annulus.** For a `K`-quasiconformal `h : X ≃ₜ M` and
an annulus embedding `e` (holomorphic, injective), for a.e. `s` the circle
`θ ↦ h(e(e^{s+iθ}))` satisfies `wLength w ≤ C e^s ∫_{(-π,π)} ρ_A`, where `ρ_A` is the annulus
coefficient of `h ∘ e`. -/
theorem circle_wLength_le_marked {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {w : M → ℝ≥0∞} {ρ : M → ℂ → ℝ≥0∞}
    (hdom : ∀ (y : M) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z)
    {h : X ≃ₜ M} {K : ℝ} (hh : IsKQuasiconformal K h) {e : ℂ → X} {r₁ r₂ : ℝ} (h0 : 0 < r₁)
    (h12 : r₁ < r₂) (he_inj : InjOn e (annulus r₁ r₂))
    (he_holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ hΓ : Continuous (fun θ : ℝ => h (e (exp ((s : ℂ) + (θ : ℂ) * I)))),
        wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-π) π)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ (fun z => h (e z))
              (exp ((s : ℂ) + (θ : ℂ) * I))) :=
  circle_wLength_le_annulusCoeff_loc (F := fun z => h (e z)) hψ hC0 hC hdom h0 h12
    (exists_local_isKQC_comp hh he_inj he_holo)
end Thurston
