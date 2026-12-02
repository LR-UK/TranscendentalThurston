module

public import Thurston.Proof.PublicDefinitions
public import Thurston.Analysis.QCBridge

@[expose] public section

open Set Function Topology

namespace TranscendentalThurston

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]

private theorem chartDomain_eq_target_inter_preimage (E : Set S) (f : S → T) (x : S) :
    chartDomain E f x = (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹'
      (E ∩ f ⁻¹' (chartAt ℂ (f x)).source) := by
  rw [chartDomain, inter_assoc]
  exact (chartAt ℂ x).image_source_inter_eq' _

theorem chartDomain_univ_eq_localDomain (f : S → T) (x : S) :
    chartDomain univ f x = Thurston.localDomain f x := by
  simp only [chartDomain_eq_target_inter_preimage, univ_inter, Thurston.localDomain]

private theorem chartDomain_eq_localDomain_inter (E : Set S) (f : S → T) (x : S) :
    chartDomain E f x = Thurston.localDomain f x ∩ (chartAt ℂ x).symm ⁻¹' E := by
  simp only [chartDomain_eq_target_inter_preimage, Thurston.localDomain,
    inter_comm E (f ⁻¹' (chartAt ℂ (f x)).source), preimage_inter, ← inter_assoc]

theorem conformalAEOn_iff_native (f : S → T) (E : Set S) :
    ConformalAEOn E f ↔ Thurston.IsConformalAEOn f E := by
  simp only [ConformalAEOn, Thurston.IsConformalAEOn, Thurston.IsConformalAEOnPlane,
    chartDomain_eq_localDomain_inter, preimage_univ, inter_univ, chartExpression, Thurston.localExpr]

theorem hasBeltramiBound_of_isKQuasiconformal {K : ℝ} {f : S ≃ₜ T}
    (hf : Thurston.IsKQuasiconformal K f) :
    HasBeltramiBound univ f ((K - 1) / (K + 1)) := by
  refine ⟨f.continuous.continuousOn, fun x _ => ?_⟩
  obtain ⟨hOpen, _, D, hWeak, hSquare, hNorm⟩ := Thurston.isQuasiregularOn_of_isKQC (hf.2 x)
  simpa only [chartDomain_univ_eq_localDomain, chartExpression, Thurston.localExpr] using
    ⟨hOpen, D, hWeak, hSquare, hNorm⟩

theorem analyticallyQuasiregularOn_of_isQuasiconformal {f : S ≃ₜ T}
    (hf : Thurston.IsQuasiconformal f) : AnalyticallyQuasiregularOn univ f := by
  obtain ⟨K, hK⟩ := hf
  have hPos : 0 < K + 1 := by linarith [hK.1]
  refine ⟨(K - 1) / (K + 1), ⟨div_nonneg (sub_nonneg.mpr hK.1) hPos.le, ?_⟩,
    hasBeltramiBound_of_isKQuasiconformal hK⟩
  exact (div_lt_one hPos).2 (by linarith)

end TranscendentalThurston
