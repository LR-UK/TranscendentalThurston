module

public import Thurston.Analysis.ActualMarkedRayComparison
public import Thurston.Analysis.ActualRayProjectedAC
public import Thurston.Analysis.MarkedRayExteriorLimit
public import Thurston.Analysis.RealMarkedRayEnergy
public import Thurston.Analysis.UniformMeasureComparison

@[expose] public section

/-! # The limiting measure of the actual calibrated pullback ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The rescaled absolute measures of the actual marked pullbacks
converge in the fixed depth marking. Their pushforwards from the
regular domain have full positive limiting mass and uniform regional
convergence relative to the original flat area. -/
theorem exists_calibrated_actual_ray_limit
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} {k : ℕ}
    (M : ℝ≥0 → ℕ → MarkedStructure S) (hc₀ : IsPullbackChain f M₀ k)
    (hc : ∀ t, IsPullbackChain f (M t) k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    (p : ∀ t, puncturedOpens ((M t 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ}
    (r : ∀ t, puncturedOpens ((M t 0).markImage A) → ℂ → ℂ) (κ : ℝ≥0 → ℝ)
    (hT : ∀ t, IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans
      ((M t 0).puncturedMarking A)) q (r t) (κ t))
    (hκ : ∀ t, (1 + κ t) / (1 - κ t) = Real.exp (2 * (t : ℝ)))
    (hDist : ∀ s t : ℝ≥0, s ≤ t → MarkedStructure.teichDist (A : Set S) (M s k) (M t k) ≤
      (t : ℝ) - (s : ℝ))
    (G : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hNorm : ∀ t : ℝ≥0, normSq (M t k) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * (t : ℝ)))))
    (hPositive : 0 < normSq (M 0 k) G)
    (η : ∀ t, AnnularFoliationRealisation G (M t k))
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    [MeasurableSpace (puncturedOpens ((M₀ 0).markImage A))]
    [BorelSpace (puncturedOpens ((M₀ 0).markImage A))]
    [MeasurableSpace (puncturedOpens ((M₀ k).markImage A))]
    [BorelSpace (puncturedOpens ((M₀ k).markImage A))]
    [∀ t, MeasurableSpace (puncturedOpens ((M t 0).markImage A))]
    [∀ t, BorelSpace (puncturedOpens ((M t 0).markImage A))]
    [∀ t, MeasurableSpace (puncturedOpens ((M t k).markImage A))]
    [∀ t, BorelSpace (puncturedOpens ((M t k).markImage A))]
    [SecondCountableTopology (puncturedOpens ((M₀ 0).markImage A))]
    [∀ t, SecondCountableTopology (puncturedOpens ((M t 0).markImage A))]
    [∀ t, SecondCountableTopology (puncturedOpens ((M t k).markImage A))]
    [∀ t, Nonempty (puncturedOpens ((M t k).markImage A))] :
    let V := puncturedRegularRayDomain f A M₀ k p₀ q
    let H := puncturedCompMap f M₀ A k p₀
    let ψ (t : ℝ) := ((M₀ k).puncturedMarking A).symm.trans ((M t.toNNReal k).puncturedMarking A)
    let ν (t : ℝ) := rayReferenceArea (ψ t) (η t.toNNReal).q t
    let lam (t : ℝ) := rayProjectedArea H V (ν t)
    letI : Nonempty (puncturedOpens ((M₀ 0).markImage A)) := ⟨p₀⟩
    ∃ (E : ℝ) (νLim : Measure (puncturedOpens ((M₀ k).markImage A))),
      0 < E ∧ IsFiniteMeasure νLim ∧ νLim Vᶜ = 0 ∧
      (∀ B, MeasurableSet B → Tendsto (fun t => ν t B) atTop (𝓝 (νLim B))) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
        ν t B ≤ νLim B + ε ∧ νLim B ≤ ν t B + ε) ∧
      (Tendsto (fun t : ℝ => Real.exp (2 * t) *
        ((quadDiffNorm (η t.toNNReal).q).toReal -
          ∫ z in ψ t '' V,
            liftedQuadraticPhase ((Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) • r t.toNNReal)
              (η t.toNNReal).q (puncturedCompMap f (M t.toNNReal) A k (p t.toNNReal)) (ψ t '' V) z
              ∂quadAreaMeasure (η t.toNNReal).q)) atTop (𝓝 0)) ∧
      let lamLim := rayProjectedArea H V νLim
      lamLim univ = ENNReal.ofReal E ∧ lamLim ≪ quadAreaMeasure q ∧
      (∀ t, lam t ≪ quadAreaMeasure q) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
        lamLim B ≤ lam t B + ε ∧ lam t B ≤ lamLim B + ε := by
  intro V H ψ ν lam
  dsimp only
  letI : Nonempty (puncturedOpens ((M₀ 0).markImage A)) := ⟨p₀⟩
  letI (t : ℝ≥0) : Nonempty (puncturedOpens ((M t 0).markImage A)) := ⟨p t⟩
  let m (t : ℝ) := M t.toNNReal k
  let Q (t : ℝ) := (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) • r t.toNNReal
  let Ht (t : ℝ) := puncturedCompMap f (M t.toNNReal) A k (p t.toNNReal)
  let Vt (t : ℝ) := puncturedRegularRayDomain f A (M t.toNNReal) k (p t.toNNReal) (r t.toNNReal)
  let e (t : ℝ) := Real.exp (2 * t) * (quadDiffNorm (η t.toNNReal).q).toReal
  have hfin (t : ℝ) : quadDiffNorm (η t.toNNReal).q ≠ ⊤ := by
    rw [(η t.toNNReal).norm_eq]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hNorm t.toNNReal)
  have hd (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      MarkedStructure.teichDist (A : Set S) (m s) (m t) ≤ t - s := by
    have h := hDist s.toNNReal t.toNNReal (by exact_mod_cast Real.toNNReal_mono hst)
    rwa [Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)] at h
  obtain ⟨E, hE, he, hEub⟩ := exists_pos_real_markedRayEnergy_limit m G
    (fun t => (η t.toNNReal).q) hd hC
    (fun t ht => by simpa only [Real.coe_toNNReal t ht] using hNorm t.toNNReal)
    (by simpa only [m, Real.toNNReal_zero] using hPositive) (fun t _ => (η t.toNNReal).norm_eq)
  have hv (t : ℝ) : Vt t = ψ t '' V := by
    ext z
    constructor
    · intro hz
      refine ⟨(ψ t).symm z, ?_, (ψ t).apply_symm_apply z⟩
      apply (punctured_regular_ray_mem_iff (f := f) (k := k) p₀ (p t.toNNReal)
        (hT t.toNNReal) ((ψ t).symm z)).1
      change ψ t ((ψ t).symm z) ∈ Vt t
      rwa [(ψ t).apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩
      exact (punctured_regular_ray_mem_iff (f := f) (k := k) p₀ (p t.toNNReal)
        (hT t.toNNReal) v).2 hv
  have hΦ (t : ℝ) : Measurable (liftedQuadraticPhase (Q t) (η t.toNNReal).q (Ht t) (ψ t '' V)) := by
    rw [← hv t]
    let ηt := η t.toNNReal
    have hQ : IsHolQuadDiff (Q t) :=
      (holQuadDiffSubmodule _).smul_mem _ (hT t.toNNReal).terminal
    have hne : (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
    obtain ⟨hVo, hH⟩ := puncturedRegularRayDomain_geometry hf hsing hA
      (hc t.toNNReal) (p t.toNNReal) (hT t.toNNReal).terminal
    refine measurable_liftedQuadraticPhase hQ ηt.holomorphic hVo hH ?_
    intro v hv
    obtain ⟨hd, hi⟩ := puncturedCompMap_holomorphic_locallyInjective hf hsing hA
      (hc t.toNNReal) (p t.toNNReal) hv.1
    exact liftQD_ne_zero_of_injOn hQ hd hi ((s26_isRegularPoint_smul hne _).2 hv.2)
  have hCompare (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :=
    actual_marked_ray_twoTime_and_angular_of_calibration hf hsing hA hcount hc₀
      (hc s.toNNReal) (hc t.toNNReal) p₀ (p s.toNNReal) (p t.toNNReal)
      hst (hT s.toNNReal) (hT t.toNNReal)
      (by simpa only [Real.coe_toNNReal s hs] using hκ s.toNNReal)
      (by simpa only [Real.coe_toNNReal t (hs.trans hst.le)] using hκ t.toNNReal)
      (η s.toNNReal) (η t.toNNReal) (hfin s) (hfin t) (E := E) (hEub t (hs.trans hst.le))
  have hAreaEval (t : ℝ) (B : Set (puncturedOpens ((M₀ k).markImage A))) (hB : MeasurableSet B) :
      ν t B = rayReferenceArea ((M t.toNNReal k).puncturedMarking A) (η t.toNNReal).q t
        (((M₀ k).puncturedMarking A).symm '' B) := by
    rw [rayReferenceArea_apply _ _ _ hB,
      rayReferenceArea_apply _ _ _ (((M₀ k).puncturedMarking A).symm.measurableEmbedding.measurableSet_image.2 hB),
      image_image]
    rfl
  have hVar (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (B) (hB : MeasurableSet B) :
      let δ := ENNReal.ofReal (e t - e s + 2 * Real.sqrt (2 * E * (e t - e s)))
      ν t B ≤ ν s B + δ ∧ ν s B ≤ ν t B + δ := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    · rw [hAreaEval t B hB, hAreaEval s B hB]
      exact (hCompare s t hs hst).1 _ (((M₀ k).puncturedMarking A).symm.measurableEmbedding.measurableSet_image.2 hB)
  have hLag : ∀ᶠ t in atTop, Real.exp (2 * t) *
      ((quadDiffNorm (η t.toNNReal).q).toReal -
        ∫ z in ψ t '' V, liftedQuadraticPhase (Q t) (η t.toNNReal).q (Ht t) (ψ t '' V) z
          ∂quadAreaMeasure (η t.toNNReal).q) ≤ 2 / (1 - Real.exp (-2)) * (e t - e (t - 1)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hs : 0 ≤ t - 1 := sub_nonneg.2 ht
    have hst : t - 1 < t := by linarith
    have h := (hCompare (t - 1) t hs hst).2
    change Real.exp (2 * t) * _ ≤ 2 / (1 - Real.exp (-(2 * (t - (t - 1))))) *
      (e t - e (t - 1)) at h
    rw [show -(2 * (t - (t - 1))) = -2 by ring] at h
    rw [← hv t]
    simpa only [Q, Real.coe_toNNReal t (by linarith)] using h
  obtain ⟨hVo, hH⟩ := puncturedRegularRayDomain_geometry hf hsing hA hc₀ p₀ (hT 0).initial
  have hDef := tendsto_rayReferenceArea_exterior_of_angular_bound ψ
    (fun t => (η t.toNNReal).q) (fun t => (η t.toNNReal).holomorphic) hfin Q Ht hVo.measurableSet hΦ he hLag
  have hAC (t : ℝ) : lam t ≪ quadAreaMeasure q :=
    actual_ray_projectedArea_absolutelyContinuous hf hsing hA hc₀ (hc t.toNNReal)
      p₀ (p t.toNNReal) (η t.toNNReal).holomorphic (hT t.toNNReal) (hκ t.toNNReal)
      (ENNReal.ofReal (Real.exp (2 * t)))
  classical
  let J := V.piecewise H (fun _ => p₀)
  have hJ : Measurable J := (show ContinuousOn H V from fun x hx =>
    (hH x hx).continuousAt.continuousWithinAt).measurable_piecewise continuousOn_const hVo.measurableSet
  have hJH (μ : Measure _) : rayProjectedArea J V μ = rayProjectedArea H V μ :=
    Measure.map_congr ((ae_restrict_mem hVo.measurableSet).mono fun _ h => piecewise_eq_of_mem _ _ _ h)
  have hJAC (t : ℝ) : rayProjectedArea J V (ν t) ≪ quadAreaMeasure q := by
    rw [hJH]
    exact hAC t
  obtain ⟨νLim, hLimFin, hLimZero, hLim, -, hMass, hLimAC, hUni⟩ :=
    exists_limit_measure_of_marked_ray_area ψ (fun t => (η t.toNNReal).q)
      (fun t => (η t.toNNReal).holomorphic) hfin (V := V) hVo.measurableSet hJ
      (ρ := quadAreaMeasure q) hE he hEub hVar hDef.2 hJAC
  rw [hJH] at hMass hLimAC
  have hUnif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
      rayProjectedArea H V νLim B ≤ lam t B + ε ∧ lam t B ≤ rayProjectedArea H V νLim B + ε := by
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := hUni ε hε
    refine ⟨t₀, fun t ht B hB => ?_⟩
    have h := ht₀ t ht B hB
    change rayProjectedArea J V νLim B ≤ rayProjectedArea J V (ν t) B + ε ∧
      rayProjectedArea J V (ν t) B ≤ rayProjectedArea J V νLim B + ε at h
    simpa only [hJH, lam] using h
  have hRef := eventually_uniform_region_comparison_to_limit ν νLim hLim
    (eventually_uniform_region_variation_of_energy_bound ν hE.le he hEub hVar)
  exact ⟨E, νLim, hE, hLimFin, hLimZero, hLim, hRef, hDef.1, hMass, hLimAC, hAC, hUnif⟩
end Thurston
