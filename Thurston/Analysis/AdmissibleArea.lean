module

public import Thurston.Cylinder.CoeffArea
public import Thurston.Cylinder.UpperTest
public import Thurston.Foliation.Basic

@[expose] public section

/-! # Area minimisation for annulus-admissible densities -/

open Set Filter MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ENNReal Real

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Pullback to a holomorphically embedded annulus costs at most the total
area of the conformal density on the surface. -/
theorem lintegral_annulusCoeff_sq_le_densityArea {ρ : Y → ℂ → ℝ≥0∞}
    (hρ : IsDensityFamily ρ) (hρe : IsExactDensityFamily ρ)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) (D : ConfAnnulus Y) :
    ∫⁻ z in D.dom, annulusCoeff ρ D.e z ^ 2 ≤ densityArea ρ := by
  have hD : IsOpen D.dom := isOpen_annulus _ _
  have hconf (z : ℂ) (hz : z ∈ D.dom) :
      DifferentiableAt ℂ (fun w => chartAt ℂ (D.e z) (D.e w)) z := by
    have hd := (mdifferentiableAt_iff_chart (mem_chart_source ℂ z)
      (mem_chart_source ℂ (D.e z))).1 (D.holo z hz)
    simpa [chartAt_self_eq, Function.comp_def] using hd.2
  have h := lintegral_annulusCoeff_sq_le_conformal hρe hP hD D.continuousOn_e D.inj
    (W := univ) (by simpa using hD.measurableSet)
    (Eventually.of_forall fun z hz =>
      let hd := hconf z hz.1
      ⟨hd.restrictScalars ℝ, (cauchyRiemann_iff.1 hd).2⟩)
  rw [densityArea_eq_tsum hρ hP]
  simpa only [preimage_univ, inter_univ] using h

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Every density admissible on the marked annuli has area at least the foliation
norm squared. Here the admissibility of a particular density is the transverse
length condition on almost every parallel circle. -/
theorem normSq_le_densityArea_of_annular_lengths (m : MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞)
    {ρ : puncturedOpens (m.markImage A) → ℂ → ℝ≥0∞}
    (hρ : IsDensityFamily ρ) (hρe : IsExactDensityFamily ρ)
    {x : ℕ → puncturedOpens (m.markImage A)}
    {P : ℕ → Set (puncturedOpens (m.markImage A))} (hP : IsChartPartition _ x P)
    (hlen : ∀ β : CurveRep A, ∀ D : ConfAnnulus (puncturedOpens (m.markImage A)),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ᵐ r ∂(volume.restrict (Ioo D.r₁ D.r₂)),
        G (Quotient.mk _ β) ≤ ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-π) π, annulusCoeff ρ D.e (Complex.polarCoord.symm (r, θ))) :
    normSq m G ≤ densityArea ρ := by
  classical
  refine iSup_le fun β => ?_
  induction β using Quotient.inductionOn with
  | h β =>
    rw [SimpleClass.mod_mk, markedMod, mul_comm]
    let R (D : ConfAnnulus (puncturedOpens (m.markImage A))) :=
      D.dom.indicator (annulusCoeff ρ D.e)
    refine curveMod_mul_sq_le R (fun D => ?_) (fun D hD => ?_) (fun D _ => ?_)
    · exact measurable_indicator_annulusCoeff hρe hρ.1 hP (isOpen_annulus _ _) D.continuousOn_e
    · filter_upwards [hlen β D hD, ae_restrict_mem measurableSet_Ioo] with r hr hrD
      refine hr.trans_eq ?_
      congr 1
      refine lintegral_congr fun θ => ?_
      unfold R
      rw [indicator_of_mem]
      show D.r₁ < ‖Complex.polarCoord.symm (r, θ)‖ ∧ ‖Complex.polarCoord.symm (r, θ)‖ < D.r₂
      rw [LiZhongQC.polarCoord_symm_eq_circleMap, norm_circleMap_zero,
        abs_of_pos (D.pos.trans hrD.1)]
      exact hrD
    · apply le_trans _ (lintegral_annulusCoeff_sq_le_densityArea hρ hρe hP D)
      apply le_of_eq
      refine setLIntegral_congr_fun (isOpen_annulus _ _).measurableSet fun z hz => ?_
      simp [R, hz]

end Thurston

