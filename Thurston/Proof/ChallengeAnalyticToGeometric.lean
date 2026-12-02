module

public import Thurston.Proof.ChallengeChartAdapter
public import Thurston.Proof.ChallengeBeltramiCoefficients
public import Thurston.Teichmuller.QCCalculus

@[expose] public section

open Set MeasureTheory Topology TopologicalSpace

namespace TranscendentalThurston

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace ℂ S] [ChartedSpace ℂ T]

/-- The analytic bound for a homeomorphism gives the native geometric
bound as soon as its weak derivative supplies the smooth approximation
in Li–Zhong's definition of generalized partials. -/
theorem isKQuasiconformal_of_hasBeltramiBound
    (hGen : ∀ {D : Opens ℂ} {g : ℂ → ℂ} {F : ℂ → ℂ →L[ℝ] ℂ},
      TauCeti.HasWeakFDerivOn volume D g F →
      ContinuousOn g D →
      LocallyIntegrableOn (fun z => ‖F z‖ ^ 2) D volume →
      LiZhongQC.HasGenPartials g (fun z => F z 1) (fun z => F z Complex.I) D 2)
    {f : S ≃ₜ T} {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (h : HasBeltramiBound univ f k) :
    Thurston.IsKQuasiconformal ((1 + k) / (1 - k)) f := by
  refine ⟨(le_div_iff₀ (sub_pos.mpr hk₁)).2 (by linarith), fun x => ?_⟩
  change LiZhongQC.IsKQC (chartExpression f x) (Thurston.localDomain f x) _
  rw [← chartDomain_univ_eq_localDomain]
  let U := chartDomain univ f x
  obtain ⟨hOpen, F, hWeak, hSquare, hNorm⟩ := h.2 x (mem_univ x)
  have hHomeo : LiZhongQC.IsHomeomorphOnto (chartExpression f x) U
      (chartExpression f x '' U) := by
    rw [show U = Thurston.localDomain f x from chartDomain_univ_eq_localDomain f x,
      Thurston.localDomain_eq_chartDomain]
    exact Thurston.isHomeomorphOnto_chartExpr f (chartAt ℂ x) (chartAt ℂ (f x))
  have hF := hWeak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have h₁ : AEStronglyMeasurable (fun z => F z 1) (volume.restrict U) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable hF
  have hI : AEStronglyMeasurable (fun z => F z Complex.I) (volume.restrict U) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_aestronglyMeasurable hF
  exact Thurston.isKQC_of_genPartials_of_complexPartBound hOpen hHomeo hk₀ hk₁ F h₁ hI
    (hGen hWeak hHomeo.1 hSquare) hNorm

end TranscendentalThurston
