module

public import Thurston.Analysis.ActualAngularMass
public import Thurston.Analysis.IntrinsicAngularMass
public import Thurston.Cylinder.CaseECost

@[expose] public section

/-! # The intrinsic angular estimate on the actual lifted ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The intrinsic exterior and angular loss along the actual ray is bounded
by the difference of the finite rescaled energies. The earlier norm bound
is expressed by the transverse density of the same foliation. -/
theorem actual_intrinsic_angular_defect_le
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ Ms Mt : ℕ → MarkedStructure S} {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hcs : IsPullbackChain f Ms k) (hct : IsPullbackChain f Mt k)
    (hR : IsQuasiconformal ((Ms k).marking.symm.trans (Mt k).marking))
    (hP : IsQuasiconformal (((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)))
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    (ps : puncturedOpens ((Ms 0).markImage A)) (pt : puncturedOpens ((Mt 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ}
    {qs : puncturedOpens ((Ms 0).markImage A) → ℂ → ℂ}
    {qt : puncturedOpens ((Mt 0).markImage A) → ℂ → ℂ}
    {s t ks kt : ℝ} (hst : s < t)
    (hTs : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Ms 0).puncturedMarking A)) q qs ks)
    (hTt : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Mt 0).puncturedMarking A)) q qt kt)
    (hKs : (1 + ks) / (1 - ks) = Real.exp (2 * s))
    (hKt : (1 + kt) / (1 - kt) = Real.exp (2 * t))
    {r : puncturedOpens ((Mt k).markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    [SecondCountableTopology (puncturedOpens ((Mt k).markImage A))]
    [Nonempty (puncturedOpens ((Mt k).markImage A))]
    [MeasurableSpace (puncturedOpens ((Mt k).markImage A))]
    [BorelSpace (puncturedOpens ((Mt k).markImage A))]
    {Es : ℝ}
    (hEs : Es ≤ Real.exp (2 * s) *
      (densityArea (transversePullbackDensity r
        (((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)))).toReal) :
    let V := puncturedRegularRayDomain f A Mt k pt qt
    let Q := (Real.exp (-(2 * t)) : ℂ) • qt
    let G := puncturedCompMap f Mt A k pt
    Real.exp (2 * t) * ((quadDiffNorm r).toReal -
      ∫ v in V, liftedQuadraticPhase Q r G V v ∂quadAreaMeasure r) ≤
        2 / (1 - Real.exp (-(2 * (t - s)))) * (Real.exp (2 * t) * (quadDiffNorm r).toReal - Es) := by
  intro V Q G
  let R := ((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
  letI : SecondCountableTopology (Ms k).carrier := (Ms k).marking.symm.secondCountableTopology
  haveI : Nonempty (puncturedOpens ((Ms k).markImage A)) := ⟨((Ms k).puncturedMarking A)
    (((Ms 0).puncturedMarking A).symm ps)⟩
  have hQ : IsHolQuadDiff Q :=
    (holQuadDiffSubmodule _).smul_mem (Real.exp (-(2 * t)) : ℂ) hTt.terminal
  have hc : (Real.exp (-(2 * t)) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-(2 * t))
  obtain ⟨hV, hG⟩ := puncturedRegularRayDomain_geometry hf hsing hA hct pt hTt.terminal
  have hQne (y : puncturedOpens ((Mt k).markImage A)) (hy : y ∈ V) :
      liftQD Q G y (chartAt ℂ y y) ≠ 0 := by
    obtain ⟨hd, hi⟩ := puncturedCompMap_holomorphic_locallyInjective hf hsing hA hct pt hy.1
    have hreg : IsRegularPoint Q (G y) := (s26_isRegularPoint_smul hc (G y)).2 hy.2
    exact liftQD_ne_zero_of_injOn hQ hd hi hreg
  have hPhi := measurable_liftedQuadraticPhase hQ hr hV hG hQne
  obtain ⟨x, P, D, hXP, hYP, hDm, hdom, hDeq, hbound⟩ :=
    exists_actual_angularMass_le hf hsing hA hcount hc₀ hcs hct hR hP p₀ ps pt hst hTs hTt hKs hKt hr hrf hEs
  have hqc : IsKQuasiconformal (Real.exp (2 * (t - s))) R :=
    (actual_punctured_ray_local_geometry hf hsing hA hcount hc₀ hcs hct hR hP p₀ ps pt hst.le hTs hTt hKs hKt).1
  have hI := integral_liftedAngularMass_eq_intrinsic (q := Q) hV hG hr hrf hqc hXP hYP hdom D hDm hDeq hPhi
  rw [integral_const_mul, hI] at hbound
  exact hbound

end Thurston
