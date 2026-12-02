module

public import Thurston.Analysis.ActualRayDilatation
public import Thurston.Analysis.MeasurableAngularMass

@[expose] public section

/-! # The integrated angular defect along the actual marked pullback ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The regular domain of the actual composite over a quadratic differential
on the punctured base. -/
def puncturedRegularRayDomain (f : LocalMap S) (A : Finset S)
    (M : ℕ → MarkedStructure S) (k : ℕ) (p : puncturedOpens ((M 0).markImage A))
    (q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ) : Set (puncturedOpens ((M k).markImage A)) :=
  {v | (v : (M k).carrier) ∈ compDomain f (A : Set S) M k ∧
    IsRegularPoint q (puncturedCompMap f M A k p v)}

/-- The actual regular domain is open and the composite is holomorphic there. -/
theorem puncturedRegularRayDomain_geometry
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p : puncturedOpens ((M 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    let V := puncturedRegularRayDomain f A M k p q
    IsOpen V ∧ ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (puncturedCompMap f M A k p) v := by
  intro V
  let D := (Subtype.val : puncturedOpens ((M k).markImage A) → (M k).carrier) ⁻¹'
    compDomain f (A : Set S) M k
  have hD : IsOpen D := (isOpen_compDomain hf A.finite_toSet.isClosed M k).preimage continuous_subtype_val
  have hd (v : puncturedOpens ((M k).markImage A)) (hv : v ∈ D) :=
    (puncturedCompMap_holomorphic_locallyInjective hf hsing hA hc p hv).1.self_of_nhds
  exact ⟨(show ContinuousOn (puncturedCompMap f M A k p) D from fun v hv =>
    (hd v hv).continuousAt.continuousWithinAt).isOpen_inter_preimage hD (isOpen_regularPoint hq),
    fun v hv => hd v hv.1⟩

/-- The angular and exterior estimate with the actual relative marking and
actual lifted direction. The earlier energy enters through its transverse
density lower bound on the common chart partition. -/
theorem exists_actual_angularMass_le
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
    {Es : ℝ}
    (hEs : Es ≤ Real.exp (2 * s) *
      (densityArea (transversePullbackDensity r
        (((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)))).toReal) :
    let R := ((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
    let V := puncturedRegularRayDomain f A Mt k pt qt
    let Q := (Real.exp (-(2 * t)) : ℂ) • qt
    let G := puncturedCompMap f Mt A k pt
    ∃ (x : ℕ → puncturedOpens ((Ms k).markImage A)) (P : ℕ → Set (puncturedOpens ((Ms k).markImage A)))
      (D : ℕ × ℂ → ℝ), IsChartPartition _ x P ∧
      IsChartPartition _ (R ∘ x) (fun i => R '' P i) ∧ Measurable D ∧
      (∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain R (x i) (R (x i))) ∧
      (∀ i, ∀ z ∈ chartAt ℂ (x i) '' P i,
        let g := MS.pairExpr R (x i) (R (x i))
        let U := (MS.pairDomain R (x i) (R (x i))) ∩
          g ⁻¹' ((chartAt ℂ (R (x i))).target ∩ (chartAt ℂ (R (x i))).symm ⁻¹' V)
        D (i, z) = U.indicator (fun w => jacobian g w * (‖r (R (x i)) (g w)‖ -
          quadraticProjection (liftQD Q G (R (x i)) (g w)) (r (R (x i)) (g w)))) z +
          Uᶜ.indicator (fun w => (transportedQuadraticArea r R (x i) (R (x i)) w).toReal) z) ∧
      ∫ p, Real.exp (2 * t) * D p ∂chartPartitionMeasure x P ≤
        2 / (1 - Real.exp (-(2 * (t - s)))) * (Real.exp (2 * t) * (quadDiffNorm r).toReal - Es) := by
  classical
  intro R V Q G
  let Vₛ := puncturedRegularRayDomain f A Ms k ps qs
  let ψs := ((M₀ k).puncturedMarking A).symm.trans ((Ms k).puncturedMarking A)
  let ψt := ((M₀ k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
  have hψ (v : puncturedOpens ((M₀ k).markImage A)) : R (ψs v) = ψt v := by
    change ((Mt k).puncturedMarking A) (((Ms k).puncturedMarking A).symm
      (((Ms k).puncturedMarking A) (((M₀ k).puncturedMarking A).symm v))) =
      ((Mt k).puncturedMarking A) (((M₀ k).puncturedMarking A).symm v)
    rw [Homeomorph.symm_apply_apply]
  have hVeq (v : puncturedOpens ((Ms k).markImage A)) : R v ∈ V ↔ v ∈ Vₛ := by
    let w := ψs.symm v
    have hw₁ : ψs w = v := ψs.apply_symm_apply v
    have hw₂ : ψt w = R v := by rw [← hψ, hw₁]
    have hs := punctured_regular_ray_mem_iff (f := f) p₀ ps hTs w
    have ht := punctured_regular_ray_mem_iff (f := f) p₀ pt hTt w
    change ψs w ∈ Vₛ ↔ w ∈ puncturedRegularRayDomain f A M₀ k p₀ q at hs
    change ψt w ∈ V ↔ w ∈ puncturedRegularRayDomain f A M₀ k p₀ q at ht
    rw [hw₁] at hs
    rw [hw₂] at ht
    exact ht.trans hs.symm
  obtain ⟨hqc, hl⟩ := actual_punctured_ray_local_geometry hf hsing hA hcount hc₀ hcs hct hR hP
    p₀ ps pt hst.le hTs hTt hKs hKt
  have hqc' : IsKQuasiconformal (Real.exp (2 * (t - s))) R := hqc
  obtain ⟨hV, hG⟩ := puncturedRegularRayDomain_geometry hf hsing hA hct pt hTt.terminal
  letI : SecondCountableTopology (Ms k).carrier := (Ms k).marking.symm.secondCountableTopology
  haveI : Nonempty (puncturedOpens ((Ms k).markImage A)) := ⟨((Ms k).puncturedMarking A)
    (((Ms 0).puncturedMarking A).symm ps)⟩
  obtain ⟨x, P, hXP, hYP, hdom⟩ := exists_qc_chartPartitions hqc'
  let g (i : ℕ) := MS.pairExpr R (x i) (R (x i))
  let T (i : ℕ) := (chartAt ℂ (R (x i))).target ∩ (chartAt ℂ (R (x i))).symm ⁻¹' V
  let U (i : ℕ) := (MS.pairDomain R (x i) (R (x i))) ∩ (g i) ⁻¹' T i
  have hUeq (i : ℕ) (z : ℂ) (hz : z ∈ MS.pairDomain R (x i) (R (x i))) :
      z ∈ U i ↔ (chartAt ℂ (x i)).symm z ∈ Vₛ := by
    let a := (chartAt ℂ (x i)).symm z
    let e := chartAt ℂ (R (x i))
    have hsrc : R a ∈ e.source := hz.2
    have hφ : e.symm (g i z) = R a := e.left_inv hsrc
    refine ⟨fun hu => (hVeq a).1 (hφ ▸ hu.2.2), fun hv => ⟨hz, e.map_source hsrc, ?_⟩⟩
    change e.symm (g i z) ∈ V
    rw [hφ]
    exact (hVeq a).2 hv
  have hQ : IsHolQuadDiff Q :=
    (holQuadDiffSubmodule _).smul_mem (Real.exp (-(2 * t)) : ℂ) hTt.terminal
  choose D hDm hDe using fun i =>
    (exists_measurable_lifted_angularMass hQ hV hG hr hqc' (x i) (R (x i))).2
  refine ⟨x, P, fun p => D p.1 p.2, hXP, hYP, measurable_from_prod_countable_right hDm,
    hdom, fun i z hz => hDe i z (hdom i hz), ?_⟩
  have hact := isDensityFamily_transversePullbackDensity hr R.continuous
  have hfin : densityArea (transversePullbackDensity r R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hrf)
      (densityArea_transversePullback_le hqc' hr)
  have hE := (integral_sq_chartPartitionMeasure_eq_densityArea hact (transversePullbackDensity_ne_top r R)
    hfin hXP).2
  refine integral_matched_angularMass_le hr hrf hst hqc' hXP hYP hdom U
    (fun i z => liftQD Q G (R (x i)) (g i z)) ?_ ?_ _ (measurable_from_prod_countable_right hDm)
    (fun i => (ae_restrict_mem (hXP.1 i).2).mono fun z hz => hDe i z (hdom i hz)) ?_
  · intro i
    have h := ae_mono (Measure.restrict_mono (hdom i) le_rfl) (hl (x i)).1
    filter_upwards [h, ae_restrict_mem (hXP.1 i).2] with z hz hz'
    exact fun hU' => hz ((hUeq i z (hdom i hz')).1 hU')
  · intro i
    have h := ae_mono (Measure.restrict_mono (hdom i) le_rfl) (hl (x i)).2
    filter_upwards [h, ae_restrict_mem (hXP.1 i).2] with z hz hz'
    exact fun hU' => hz (fun hs => hU' ((hUeq i z (hdom i hz')).2 hs))
  · rwa [hE]

end Thurston
