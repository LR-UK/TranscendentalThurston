module

public import Thurston.Analysis.QuadAreaInChart

@[expose] public section

/-! # Signed integration against quadratic area in one preferred chart -/

open Set Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]

/-- Computing an intrinsic area integral on a single chart uses the absolute
quadratic coefficient as its density. Values of the inverse chart off its
domain are irrelevant to the integral. -/
theorem setIntegral_quadAreaMeasure_eq_in_chart {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (x : X) {W : Set X} (hW : MeasurableSet W) (hWx : W ⊆ (chartAt ℂ x).source)
    {F : X → ℝ} (hF : Measurable F) :
    (∫ v in W, F v ∂quadAreaMeasure q) =
      ∫ z in chartAt ℂ x '' W, ‖q x z‖ * F ((chartAt ℂ x).symm z) := by
  classical
  let e := chartAt ℂ x
  let E := e.target.piecewise e.symm (fun _ => x)
  have hE : Measurable E := e.continuousOn_symm.measurable_piecewise continuousOn_const
    e.open_target.measurableSet
  have hchoose (z : ℂ) (hz : z ∈ e.target) : E z = e.symm z := piecewise_eq_of_mem _ _ _ hz
  have himage (U : Set X) (hU : U ⊆ e.source) :
      e '' U = e.target ∩ E ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨e.map_source (hU hv), ?_⟩
      change E (e v) ∈ U
      rw [hchoose _ (e.map_source (hU hv)), e.left_inv (hU hv)]
      exact hv
    · rintro ⟨hz, hv⟩
      exact ⟨e.symm z, hchoose _ hz ▸ hv, e.right_inv hz⟩
  let D := e '' W
  have hD : MeasurableSet D := by
    dsimp only [D]
    rw [himage _ hWx]
    exact e.open_target.measurableSet.inter (hE hW)
  let ρ := e.target.indicator (fun z => ENNReal.ofReal ‖q x z‖)
  have hρ : Measurable ρ := by
    have hc : ContinuousOn (fun z => ENNReal.ofReal ‖q x z‖) e.target :=
      (ENNReal.continuous_ofReal.comp continuous_norm).comp_continuousOn (hq.2 x).continuousOn
    exact hc.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have hρe (z : ℂ) (hz : z ∈ D) : ρ z = ENNReal.ofReal ‖q x z‖ := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact indicator_of_mem (e.map_source (hWx hv)) _
  have hμ : (quadAreaMeasure q).restrict W = Measure.map E ((volume.restrict D).withDensity ρ) := by
    ext U hU
    rw [Measure.restrict_apply hU, Measure.map_apply hE hU, withDensity_apply _ (hE hU),
      Measure.restrict_restrict (hE hU), quadAreaMeasure_apply_of_subset_chart hq x (hU.inter hW)
        (inter_subset_right.trans hWx)]
    have hEq : E ⁻¹' U ∩ D = e '' (U ∩ W) := by
      dsimp only [D]
      rw [himage W hWx, himage (U ∩ W) (inter_subset_right.trans hWx)]
      ext z
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rw [hEq]
    symm
    exact setLIntegral_congr_fun (by rw [← hEq]; exact (hE hU).inter hD) fun z hz =>
      hρe z (image_mono inter_subset_right hz)
  have hρfin : ∀ᵐ z ∂volume.restrict D, ρ z < ⊤ := by
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [hρe z hz]
    exact ENNReal.ofReal_lt_top
  rw [hμ, integral_map hE.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hρ hρfin]
  apply setIntegral_congr_fun hD
  intro z hz
  have hzE : z ∈ e.target := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact e.map_source (hWx hv)
  change (ρ z).toReal • F (E z) = _
  rw [hρe z hz, ENNReal.toReal_ofReal (norm_nonneg _), hchoose z hzE, smul_eq_mul]

end Thurston
