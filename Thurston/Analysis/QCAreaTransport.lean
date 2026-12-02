module

public import Thurston.Analysis.AreaChange
public import LiZhongQC.Ch01.S09_AnalyticProperties

@[expose] public section

/-! # The weighted area transported by a quasiconformal chart change -/

open Set Filter MeasureTheory LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

/-- Change of variables with an arbitrary nonnegative coefficient, on any
measurable subset of a quasiconformal chart domain. -/
theorem lintegral_image_eq_lintegral_qc_jacobian {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsKQC f D K) {S : Set ℂ} (hS : MeasurableSet S) (hSD : S ⊆ D)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in f '' S, g w = ∫⁻ z in S, ENNReal.ofReal (jacobian f z) * g (f z) := by
  let E := S ∩ {z | DifferentiableAt ℝ f z}
  have hE : MeasurableSet E := hS.inter (measurableSet_of_differentiableAt ℝ f)
  have hES : E ⊆ S := inter_subset_left
  have hnull : volume (S \ E) = 0 := by
    have h := thm9_3_differentiable_ae hf
    rw [ae_restrict_iff' hf.1.measurableSet, ae_iff] at h
    refine measure_mono_null ?_ h
    intro z hz
    change ¬ (z ∈ D → DifferentiableAt ℝ f z)
    intro hd
    exact hz.2 ⟨hz.1, hd (hSD hz.1)⟩
  have hi0 : volume (f '' (S \ E)) = 0 :=
    ac_n_volume_image_null_of_isKQC hf (fun _ hz => hSD hz.1) hnull
  have hi : f '' E ⊆ f '' S := image_mono hES
  have hiAE : f '' S =ᵐ[volume] f '' E := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_ hi0, by rw [sdiff_eq_empty.2 hi, measure_empty]⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hnot⟩
    exact ⟨z, ⟨hz, fun h => hnot (mem_image_of_mem f h)⟩, rfl⟩
  have hAE : S =ᵐ[volume] E :=
    ae_eq_set.2 ⟨hnull, by rw [sdiff_eq_empty.2 hES, measure_empty]⟩
  rw [Measure.restrict_congr_set hiAE, Measure.restrict_congr_set hAE]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE
    (fun z hz => hz.2.hasFDerivAt.hasFDerivWithinAt)
    (hf.2.2.1.2.1.mono (hES.trans hSD)) g]
  refine setLIntegral_congr_fun hE fun z hz => ?_
  have e : (fderiv ℝ f z).det = jacobian f z := det_fderiv_eq_jacobian hz.2
  rw [e, abs_of_nonneg (ac_j_jacobian_nonneg hf (hSD hz.1) hz.2)]

end Thurston
