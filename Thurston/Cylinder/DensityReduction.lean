module

public import Thurston.Cylinder.AsymptoticUpper
public import Thurston.Cylinder.CircleSpeed
public import Thurston.Analysis.PolarNull

@[expose] public section

/-! # Reduction of the density hypothesis to annulus coefficients (assembly skeleton)

The planar densities of `CylinderDensityHyp` are taken as annulus coefficients
`ρ Ann = 1_{Ann.dom} · annulusCoeff ρ_Y (G_t Ann)` of one density `ρ_Y` on a fixed surface `Y` (depending only on
the auxiliary cost `a`), where `G_t Ann : ℂ → Y` is the testing annulus composed with the marking
into `Y` (DENSITY-PLAN, skeleton). The length clause may then be proved in the log-polar form
produced by the circle bounds (`circle_wLength_le_marked`, `one_le_circle_integral_of_mem`), and
measurability is `measurable_indicator_annulusCoeff`.

* `cylinderDensityHyp_of_annulusCoeff`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Real Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- **Reduction of `CylinderDensityHyp` to annulus coefficients.** -/
theorem cylinderDensityHyp_of_annulusCoeff (M : ℝ → MarkedStructure S)
    (β : C(Circle, LiZhongQC.puncturedOpens A)) (b : ℝ) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y]
    (G : ∀ t : ℝ, ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)) → ℂ → Y)
    (H : ∀ a : ℝ, 0 < a → ∃ (C : ℝ) (ρ : Y → ℂ → ℝ≥0∞), ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ,
      ∀ t ≥ T,
      (∀ Ann : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)),
        Measurable (Ann.dom.indicator (annulusCoeff ρ (G t Ann)))) ∧
      (∀ Ann : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)),
        Ann.HasCore (((M t).puncturedMarking A : C(LiZhongQC.puncturedOpens A,
          LiZhongQC.puncturedOpens ((M t).markImage A))).comp β) →
        ∀ᵐ s ∂(volume.restrict (Ioo (Real.log Ann.r₁) (Real.log Ann.r₂))),
          ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ (G t Ann)
              (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) ∧
      (∀ Ann : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)),
        Ann.HasCore (((M t).puncturedMarking A : C(LiZhongQC.puncturedOpens A,
          LiZhongQC.puncturedOpens ((M t).markImage A))).comp β) →
        ∫⁻ z in Ann.dom, annulusCoeff ρ (G t Ann) z ^ 2 ≤
          ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C))) :
    CylinderDensityHyp M β b := by
  intro a ha
  obtain ⟨C, ρ, hH⟩ := H a ha
  refine ⟨C, fun δ h1 h2 => ?_⟩
  obtain ⟨T, hT⟩ := hH δ h1 h2
  refine ⟨T, fun t ht => ⟨fun Ann => Ann.dom.indicator (annulusCoeff ρ (G t Ann)), (hT t ht).1,
    fun Ann hc => ?_, fun Ann hc => ?_⟩⟩
  · refine ae_polar_length_of_log _ Ann.pos Ann.lt ?_
    filter_upwards [(hT t ht).2.1 Ann hc, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    refine hs.trans_eq ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hmem : Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I) ∈ Ann.dom := by
      show Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I) ∈ LiZhongQC.annulus Ann.r₁ Ann.r₂
      have hn : ‖Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp s := by
        rw [Complex.norm_exp]; simp
      have h1 : Real.log Ann.r₁ < s := hsI.1
      have h2 : s < Real.log Ann.r₂ := hsI.2
      refine ⟨?_, ?_⟩ <;> rw [hn]
      · rw [← Real.exp_log Ann.pos]; exact Real.exp_lt_exp.2 h1
      · rw [← Real.exp_log (Ann.pos.trans Ann.lt)]; exact Real.exp_lt_exp.2 h2
    rw [indicator_of_mem hmem]
  · refine le_trans (le_of_eq ?_) ((hT t ht).2.2 Ann hc)
    refine setLIntegral_congr_fun (LiZhongQC.isOpen_annulus Ann.r₁ Ann.r₂).measurableSet fun z hz => ?_
    show Ann.dom.indicator (annulusCoeff ρ (G t Ann)) z ^ 2 = _
    rw [indicator_of_mem hz]

end Thurston
