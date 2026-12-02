module

public import Thurston.Analysis.LiftedRayGeometry
public import Thurston.Analysis.PuncturedRayMaps

@[expose] public section

/-! # The regular derivative of the actual relative pullback marking -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- In the actual marked pullback regular locus, the relative marking is the
area-preserving stretch in the normalised lifted quadratic coordinates.
The factors are taken in any two preferred chart expressions used for area. -/
theorem exists_actual_punctured_relMarking_stretch
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M₀ Ms Mt : ℕ → MarkedStructure S} {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hcs : IsPullbackChain f Ms k) (hct : IsPullbackChain f Mt k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    (ps : puncturedOpens ((Ms 0).markImage A)) (pt : puncturedOpens ((Mt 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {qs : puncturedOpens ((Ms 0).markImage A) → ℂ → ℂ}
    {qt : puncturedOpens ((Mt 0).markImage A) → ℂ → ℂ}
    {s t ks kt : ℝ}
    (hTs : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Ms 0).puncturedMarking A)) q qs ks)
    (hTt : IsTeichmullerMap (((M₀ 0).puncturedMarking A).symm.trans ((Mt 0).puncturedMarking A)) q qt kt)
    (hKs : (1 + ks) / (1 - ks) = Real.exp (2 * s))
    (hKt : (1 + kt) / (1 - kt) = Real.exp (2 * t))
    {v : puncturedOpens ((M₀ k).markImage A)}
    (hv : (v : (M₀ k).carrier) ∈ compDomain f (A : Set S) M₀ k)
    (hreg : IsRegularPoint q (puncturedCompMap f M₀ A k p₀ v))
    (a : puncturedOpens ((Ms k).markImage A)) (b : puncturedOpens ((Mt k).markImage A)) :
    let ψs := ((M₀ k).puncturedMarking A).symm.trans ((Ms k).puncturedMarking A)
    let ψt := ((M₀ k).puncturedMarking A).symm.trans ((Mt k).puncturedMarking A)
    let R := ψs.symm.trans ψt
    let z := chartAt ℂ a (ψs v)
    let G := MS.pairExpr R a b
    ψs v ∈ (chartAt ℂ a).source → ψt v ∈ (chartAt ℂ b).source → DifferentiableAt ℝ G z →
    ∃ c d : ℂ,
      fderiv ℝ G z = (ContinuousLinearMap.mul ℝ ℂ d).comp
        ((rayStretchLinear (t - s)).comp (ContinuousLinearMap.mul ℝ ℂ c)) ∧
      liftQD ((Real.exp (-(2 * t)) : ℂ) • qt) (puncturedCompMap f Mt A k pt) b (G z) * d ^ 2 = 1 := by
  intro ψs ψt R z G ha hb hd
  let φs := ((M₀ 0).puncturedMarking A).symm.trans ((Ms 0).puncturedMarking A)
  let φt := ((M₀ 0).puncturedMarking A).symm.trans ((Mt 0).puncturedMarking A)
  let G₀ := puncturedCompMap f M₀ A k p₀
  let Gs := puncturedCompMap f Ms A k ps
  let Gt := puncturedCompMap f Mt A k pt
  obtain ⟨F, hF₀, hFc, hFa, hFn⟩ := exists_unrotated_ray_parameter hq hreg
  have hFa' : AnalyticAt ℂ (fun z => chartAt ℂ (F 0) (F z)) 0 := by rwa [hF₀]
  have hFn' : ∀ᶠ z in 𝓝 (0 : ℂ),
      q (F 0) (chartAt ℂ (F 0) (F z)) * deriv (fun w => chartAt ℂ (F 0) (F w)) z ^ 2 = 1 := by
    rwa [hF₀]
  obtain ⟨hG₀, hG₀i⟩ := puncturedCompMap_holomorphic_locallyInjective hf hsing hA hc₀ p₀ hv
  obtain ⟨inv, hinv, hinvL, hinvR⟩ := MS.exists_holomorphic_localInverse hG₀ hG₀i
  let E := inv ∘ F
  have hE₀ : E 0 = v := by
    change inv (F 0) = v
    rw [hF₀]
    exact hinvL.self_of_nhds
  have hEc : ContinuousAt E 0 :=
    (show ContinuousAt inv (F 0) by rw [hF₀]; exact hinv.self_of_nhds.continuousAt).comp hFc
  have hEq : G₀ ∘ E =ᶠ[𝓝 0] F := by
    have ht : Tendsto F (𝓝 0) (𝓝 (G₀ v)) := by
      change Tendsto F (𝓝 0) (𝓝 (puncturedCompMap f M₀ A k p₀ v))
      rw [← hF₀]
      exact hFc.tendsto
    filter_upwards [ht.eventually hinvR] with w hw
    exact hw
  have hDom : ∀ᶠ w in 𝓝 (0 : ℂ), (E w : (M₀ k).carrier) ∈ compDomain f (A : Set S) M₀ k := by
    have hO := isOpen_compDomain hf A.finite_toSet.isClosed M₀ k
    have hc := continuous_subtype_val.continuousAt.comp hEc
    apply hc.eventually (hO.mem_nhds ?_)
    change (E 0 : (M₀ k).carrier) ∈ _
    rwa [hE₀]
  have hEqs : Gs ∘ ψs ∘ E =ᶠ[𝓝 0] φs ∘ F := by
    filter_upwards [hDom, hEq] with w hw he
    exact (puncturedCompMap_comp_markings M₀ Ms k p₀ ps (E w) hw).trans (congrArg φs he)
  have hEqt : Gt ∘ ψt ∘ E =ᶠ[𝓝 0] φt ∘ F := by
    filter_upwards [hDom, hEq] with w hw he
    exact (puncturedCompMap_comp_markings M₀ Mt k p₀ pt (E w) hw).trans (congrArg φt he)
  have hvs : (ψs (E 0) : (Ms k).carrier) ∈ compDomain f (A : Set S) Ms k := by
    rw [hE₀]
    exact (punctured_compDomain_mem_iff (f := f) M₀ Ms k v).2 hv
  have hvt : (ψt (E 0) : (Mt k).carrier) ∈ compDomain f (A : Set S) Mt k := by
    rw [hE₀]
    exact (punctured_compDomain_mem_iff (f := f) M₀ Mt k v).2 hv
  obtain ⟨hGs, hGsi⟩ := puncturedCompMap_holomorphic_locallyInjective hf hsing hA hcs ps hvs
  obtain ⟨hGt, hGti⟩ := puncturedCompMap_holomorphic_locallyInjective hf hsing hA hct pt hvt
  obtain ⟨c, hc, hcS, -⟩ := exists_lifted_normalised_ray_parameter hTs hKs hFc hFa' hFn' hEc
    hGs hGsi hEqs a (hE₀.symm ▸ ha)
  obtain ⟨d, _, hdT, hdq⟩ := exists_lifted_normalised_ray_parameter hTt hKt hFc hFa' hFn' hEc
    hGt hGti hEqt b (hE₀.symm ▸ hb)
  let Fs := ψs ∘ E ∘ unstretch (-s)
  let Ft := ψt ∘ E ∘ unstretch (-t)
  have hzero (u : ℝ) : unstretch u 0 = 0 := Complex.ext (by simp) (by simp)
  have hFs₀ : Fs 0 = ψs v := by simp only [Fs, Function.comp_apply, hzero, hE₀]
  have hFt₀ : Ft 0 = ψt v := by simp only [Ft, Function.comp_apply, hzero, hE₀]
  have hFsc : ContinuousAt Fs 0 := ψs.continuous.continuousAt.comp_of_eq
    (hEc.comp_of_eq (continuous_unstretch (-s)).continuousAt (hzero _)) rfl
  have hmatch : R ∘ Fs =ᶠ[𝓝 0] Ft ∘ unstretch (t - s) :=
    Filter.EventuallyEq.of_eq (relMarking_comp_rayParam E ψs ψt s t)
  refine ⟨c⁻¹, d, exists_fderiv_pairExpr_factor_of_local_stretch a b
    (hFs₀.symm ▸ ha) (hFt₀.symm ▸ hb) (congrArg (chartAt ℂ a) hFs₀) hmatch hc hcS hdT hFsc hd, ?_⟩
  have hGz : G z = chartAt ℂ b (ψt v) := by
    change chartAt ℂ b (ψt (ψs.symm ((chartAt ℂ a).symm (chartAt ℂ a (ψs v))))) = _
    rw [(chartAt ℂ a).left_inv ha, ψs.symm_apply_apply]
  rw [hGz]
  simpa only [hE₀] using hdq

end Thurston
