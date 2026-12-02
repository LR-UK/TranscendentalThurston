module

public import Thurston.Analysis.TransverseDensityTarget
public import Thurston.Analysis.TransverseAnnulus
public import Thurston.Analysis.AdmissibleArea

@[expose] public section

/-! # The covector of the relative marking is an annulus-admissible test density -/

open Set Filter Function Complex Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The annulus coefficient of the pulled-back density agrees with the operator
norm computed directly after the composition into the target. -/
theorem ConfAnnulus.annulusCoeff_transversePullbackDensity (D : ConfAnnulus X)
    (q : Y → ℂ → ℂ) (h : X → Y) {z : ℂ} (hz : z ∈ D.dom) :
    annulusCoeff (transversePullbackDensity q h) D.e z =
      transverseAnnulusCoeff q (h ∘ D.e) z := by
  let x := D.e z
  let y := h x
  let τ := fun w => chartAt ℂ x (D.e w)
  let g := fun w => chartAt ℂ y (h ((chartAt ℂ x).symm w))
  let U := D.dom ∩ D.e ⁻¹' (chartAt ℂ x).source
  have hU : IsOpen U := D.continuousOn_e.isOpen_inter_preimage
    (isOpen_annulus _ _) (chartAt ℂ x).open_source
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hzU : z ∈ U := ⟨hz, hx⟩
  have hτ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hw.2).comp w (D.holo w hw.1)).differentiableAt
  have hτi : InjOn τ U := fun u hu v hv he =>
    D.inj hu.1 hv.1 ((chartAt ℂ x).injOn hu.2 hv.2 he)
  have hev : (fun w => chartAt ℂ y (h (D.e w))) =ᶠ[𝓝 z] g ∘ τ := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact congrArg (fun a => chartAt ℂ y (h a)) ((chartAt ℂ x).left_inv hw.2).symm
  have hτd : fderiv ℝ τ z = ContinuousLinearMap.mul ℝ ℂ (deriv τ z) :=
    ((hτ.self_of_nhds.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext v; simp [mul_comm])).fderiv
  unfold annulusCoeff transversePullbackDensity transverseAnnulusCoeff
  rw [indicator_of_mem ((chartAt ℂ x).map_source hx), (chartAt ℂ x).left_inv hx]
  change (ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (chartAt ℂ y y))
      (fderiv ℝ g (τ z))))) * ‖fderiv ℝ τ z‖ₑ =
    ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (chartAt ℂ y y))
      (fderiv ℝ (fun w => chartAt ℂ y (h (D.e w))) z)))
  rw [hev.fderiv_eq, fderiv_comp_holomorphic_source hτ ⟨U, hU.mem_nhds hzU, hτi⟩,
    sqrt_pulledTransverseDensitySq_comp_mul, hτd, ← ofReal_norm,
    ContinuousLinearMap.opNorm_mul_apply, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- The calibrated foliation length is bounded by the actual pulled-back conformal
density on almost every parallel circle of a given annulus. -/
theorem ConfAnnulus.ae_transversePullback_length (D : ConfAnnulus X)
    {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h) (q : Y → ℂ → ℂ)
    {L : ℝ≥0∞}
    (hcal : ∀ s ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
      LocallyACCircle (h ∘ D.e) s → L ≤ transverseLogCircleLength q (h ∘ D.e) s) :
    ∀ᵐ r ∂(volume.restrict (Ioo D.r₁ D.r₂)),
      L ≤ ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-π) π, annulusCoeff (transversePullbackDensity q h) D.e
          (Complex.polarCoord.symm (r, θ)) := by
  filter_upwards [D.ae_transverse_length_test hh q hcal, ae_restrict_mem measurableSet_Ioo] with r hr hrD
  have he (θ : ℝ) : Complex.polarCoord.symm (r, θ) ∈ D.dom := by
    change D.r₁ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < D.r₂
    rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos (D.pos.trans hrD.1)]
    exact hrD
  simp_rw [D.annulusCoeff_transversePullbackDensity q h (he _)]
  exact hr

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Annular transverse-length calibration makes the pullback covector density
admissible for the fixed marked foliation, with the corresponding area lower bound. -/
theorem normSq_le_densityArea_transversePullback (m : MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞)
    {h : puncturedOpens (m.markImage A) ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → puncturedOpens (m.markImage A)}
    {P : ℕ → Set (puncturedOpens (m.markImage A))} (hP : IsChartPartition _ x P)
    (hcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ s ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle (h ∘ D.e) s →
        G (Quotient.mk _ β) ≤ transverseLogCircleLength q (h ∘ D.e) s) :
    normSq m G ≤ densityArea (transversePullbackDensity q h) := by
  refine normSq_le_densityArea_of_annular_lengths m G
    (isDensityFamily_transversePullbackDensity hq h.continuous)
    (isExactDensityFamily_transversePullbackDensity q h) hP ?_
  intro β D hD
  exact D.ae_transversePullback_length hh q (hcal β D hD)

end Thurston
