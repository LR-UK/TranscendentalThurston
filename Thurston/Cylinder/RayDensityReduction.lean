module

public import Thurston.Cylinder.RayArea
public import Thurston.Cylinder.DensityReduction

@[expose] public section

/-! # Density reduction on the marked ray -/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : SurfaceDynamics.LocalMap S}

/-- The regional area budgets and the eventual length bound on the same base density give
the cylinder density hypothesis on the ray. -/
theorem cylinderDensityHyp_of_ray_length {A : Finset S} (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} (M : ℝ → ℕ → MarkedStructure S) {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hc : ∀ t ≥ 0, IsPullbackChain f (M t) k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    (hU₀ : ∀ y ∈ compDomain f (A : Set S) M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0)
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (M t 0).carrier) (TU : U₀ ≃ₜ U)
      (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : U₀, ((TU x : U) : (M t 0).carrier) =
        ((M₀ 0).marking.symm.trans (M t 0).marking) x) ∧
      IsTeichmullerMap TU q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    [MeasurableSpace (M₀ k).carrier] [BorelSpace (M₀ k).carrier]
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P)
    (β : C(Circle, puncturedOpens A)) (b : ℝ) :
    let V := compDomain f (A : Set S) M₀ k ∩
      compMapU f M₀ k U₀ p₀ ⁻¹' {y | IsRegularPoint q y}
    let F : ∀ t, ConfAnnulus (puncturedOpens ((M t k).markImage A)) → ℂ → (M₀ k).carrier :=
      fun t Ann z => ((M₀ k).marking.symm.trans (M t k).marking).symm (Ann.e z)
    (∀ a : ℝ, 0 < a → ∃ (ρ : (M₀ k).carrier → ℂ → ℝ≥0∞) (C : ℝ),
      IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧
      chartDensityMeasure ρ x P V ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) ∧
      0 ≤ C ∧ chartDensityMeasure ρ x P Vᶜ ≤ ENNReal.ofReal C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, ∀ t ≥ T,
      ∀ Ann : ConfAnnulus (puncturedOpens ((M t k).markImage A)),
        Ann.HasCore (((M t k).puncturedMarking A : C(puncturedOpens A,
          puncturedOpens ((M t k).markImage A))).comp β) →
        ∀ᵐ s ∂(volume.restrict (Ioo (Real.log Ann.r₁) (Real.log Ann.r₂))),
          ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (Real.exp s) *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ (F t Ann)
              (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) →
    CylinderDensityHyp (fun t => M t k) β b := by
  intro V F h
  refine cylinderDensityHyp_of_annulusCoeff (fun t => M t k) β b F (fun a ha => ?_)
  obtain ⟨ρ, C, hρ, hρe, hρV, hC, hρE, hlen⟩ := h a ha
  refine ⟨C, ρ, fun δ hδ hδ' => ?_⟩
  obtain ⟨T, hT⟩ := hlen δ hδ hδ'
  refine ⟨max T 0, fun t ht => ⟨fun Ann => ?_, hT t ((le_max_left _ _).trans ht),
    fun Ann _ => ?_⟩⟩
  · exact measurable_indicator_annulusCoeff_testing (M₀ := M₀) (M₁ := M t) Ann hρ hρe hP
  · have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    obtain ⟨U, TU, q', kk, hTU, hTeich, hK⟩ := hray t ht0
    exact area_clause_testing_regular A.finite_toSet hf A.finite_toSet.isClosed hsing hA hcount
      hc₀ (hc t ht0) hTU hq hqne hTeich hK ht0 hU₀ p₀ Ann hρe hP hC hρV hρE

end Thurston
