module

public import Thurston.Analysis.ActualRayStretch
public import Thurston.Analysis.PuncturedRayExterior
public import Thurston.Analysis.PuncturedRayRegular
public import Thurston.Analysis.SharpRayDilatation

@[expose] public section

/-! # Relative dilatation for the actual marked pullback rays -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The sharp relative dilatation, regular derivative and exterior
conformality hold in the actual punctured surface charts. -/
theorem actual_punctured_ray_local_geometry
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
    {s t ks kt : ℝ} (hst : s ≤ t)
    (hTs : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Ms 0).puncturedMarking A)) q qs ks)
    (hTt : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Mt 0).puncturedMarking A)) q qt kt)
    (hKs : (1 + ks) / (1 - ks) = Real.exp (2 * s))
    (hKt : (1 + kt) / (1 - kt) = Real.exp (2 * t)) :
    let R := ((Ms k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
    let V : Set (puncturedOpens ((Ms k).markImage A)) :=
      {v | (v : (Ms k).carrier) ∈ compDomain f (A : Set S) Ms k ∧
        IsRegularPoint qs (puncturedCompMap f Ms A k ps v)}
    IsKQuasiconformal (Real.exp (2 * (t - s))) R ∧ ∀ a,
      let g := MS.pairExpr R a (R a)
      let W := MS.pairDomain R a (R a)
      let V' := (chartAt ℂ a).symm ⁻¹' V
      (∀ᵐ z ∂volume.restrict W, z ∈ V' → ∃ c d : ℂ,
        fderiv ℝ g z = (ContinuousLinearMap.mul ℝ ℂ d).comp
          ((rayStretchLinear (t - s)).comp (ContinuousLinearMap.mul ℝ ℂ c)) ∧
        liftQD ((Real.exp (-(2 * t)) : ℂ) • qt) (puncturedCompMap f Mt A k pt) (R a) (g z) * d ^ 2 = 1) ∧
      (∀ᵐ z ∂volume.restrict W, z ∉ V' → dzbar g z = 0) := by
  intro R V
  have hP' := hP
  obtain ⟨K, hK, hKL⟩ := hP'
  let ψs := ((M₀ k).puncturedMarking A).symm.trans ((Ms k).puncturedMarking A)
  let ψt := ((M₀ k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
  have hRel : ψs.symm.trans ψt = R := by
    apply Homeomorph.ext
    intro v
    change ((Mt k).puncturedMarking A)
      (((M₀ k).puncturedMarking A).symm
        (((M₀ k).puncturedMarking A) (((Ms k).puncturedMarking A).symm v))) =
      ((Mt k).puncturedMarking A) (((Ms k).puncturedMarking A).symm v)
    rw [Homeomorph.symm_apply_apply]
  have hlocal (a : puncturedOpens ((Ms k).markImage A)) :
      let g := MS.pairExpr R a (R a)
      let W := MS.pairDomain R a (R a)
      let V' := (chartAt ℂ a).symm ⁻¹' V
      (∀ᵐ z ∂volume.restrict W, z ∈ V' → ∃ c d : ℂ,
        fderiv ℝ g z = (ContinuousLinearMap.mul ℝ ℂ d).comp
          ((rayStretchLinear (t - s)).comp (ContinuousLinearMap.mul ℝ ℂ c)) ∧
        liftQD ((Real.exp (-(2 * t)) : ℂ) • qt) (puncturedCompMap f Mt A k pt) (R a) (g z) * d ^ 2 = 1) ∧
      (∀ᵐ z ∂volume.restrict W, z ∉ V' → dzbar g z = 0) := by
    intro g W V'
    have hqc : IsKQC g W K := hKL a
    have hw : IsOpen W := MS.isOpen_pairDomain R.continuous a (R a)
    constructor
    · filter_upwards [thm9_3_differentiable_ae hqc, ae_restrict_mem hw.measurableSet] with z hdz hz
      intro hzV
      let w := (chartAt ℂ a).symm z
      let v := ψs.symm w
      have hsv : ψs v = w := ψs.apply_symm_apply w
      have htv : ψt v = R w := by
        change (ψs.symm.trans ψt) w = R w
        rw [hRel]
      have hWz : z ∈ (chartAt ℂ a).target ∧ R w ∈ (chartAt ℂ (R a)).source := hz
      have hwV : ψs v ∈ V := hsv.symm ▸ hzV
      have ⟨hv, hreg⟩ := (punctured_regular_ray_mem_iff (f := f) p₀ ps hTs v).1 hwV
      have ha : ψs v ∈ (chartAt ℂ a).source := by
        rw [hsv]
        exact (chartAt ℂ a).map_target hWz.1
      have hb : ψt v ∈ (chartAt ℂ (R a)).source := htv.symm ▸ hWz.2
      have hz' : chartAt ℂ a (ψs v) = z := by
        rw [hsv]
        exact (chartAt ℂ a).right_inv hWz.1
      have he := exists_actual_punctured_relMarking_stretch hf hsing hA hc₀ hcs hct p₀ ps pt
        hTs.initial hTs hTt hKs hKt (v := v) hv hreg a (R a)
      change ψs v ∈ _ → ψt v ∈ _ → DifferentiableAt ℝ
        (MS.pairExpr (ψs.symm.trans ψt) a (R a)) (chartAt ℂ a (ψs v)) → _ at he
      rw [hRel, hz'] at he
      exact he ha hb hdz
    · have he := ae_dzbar_punctured_relMarking_off_regular hf hsing hA hcount hcs hct
        hR hP ps hTs.terminal (show qs ≠ 0 from by
          obtain ⟨x, hx⟩ := (s26d_a_frequently_regular hTs.initial hTs.initial_ne (p₀)).exists
          intro h
          have hr := (hTs.regular x hx).1
          rw [h] at hr
          exact hr rfl) a
      filter_upwards [ae_mono Measure.restrict_le_self he, ae_restrict_mem hw.measurableSet] with z hz hzW
      exact hz hzW
  refine ⟨⟨Real.one_le_exp (by positivity [sub_nonneg.2 hst]), fun a => ?_⟩, hlocal⟩
  exact isKQC_of_ae_rayStretch_and_exterior (hKL a) (sub_nonneg.2 hst)
    ((hlocal a).1.mono fun _ h hm => (h hm).imp fun _ h => h.imp fun _ h => h.1)
    (hlocal a).2

end Thurston
