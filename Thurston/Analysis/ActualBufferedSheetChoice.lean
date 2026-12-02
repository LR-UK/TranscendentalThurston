module

public import Thurston.Analysis.UniformBufferedSheets
public import Thurston.Analysis.CompactFromMeasureLimit
public import Thurston.Analysis.PuncturedIterateSplit

@[expose] public section

/-! # Choosing a definite-area sheet of the actual marked iterate -/

open Set Function Filter MeasureTheory Metric Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- A retained sheet in an actual conformal chart is selected using
the compact tightness of the limiting measure in one fixed marking.
The sheet is lifted in the full regular covering, allowing the
target chart to contain zeros of the reference differential. -/
theorem exists_actual_buffered_sheet_of_projected_positive_chart
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (M : ℕ → ℕ → MarkedStructure S) (hc : ∀ n, IsPullbackChain f (M n) k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A)) (p : ∀ n, puncturedOpens ((M n 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    [SecondCountableTopology (puncturedOpens ((M₀ k).markImage A))]
    [MeasurableSpace (puncturedOpens ((M₀ k).markImage A))]
    [BorelSpace (puncturedOpens ((M₀ k).markImage A))]
    [MeasurableSpace (puncturedOpens ((M₀ 0).markImage A))]
    [BorelSpace (puncturedOpens ((M₀ 0).markImage A))]
    [∀ n, SecondCountableTopology (puncturedOpens ((M n k).markImage A))]
    [∀ n, Nonempty (puncturedOpens ((M n k).markImage A))]
    [∀ n, MeasurableSpace (puncturedOpens ((M n k).markImage A))]
    [∀ n, BorelSpace (puncturedOpens ((M n k).markImage A))]
    [∀ n, SecondCountableTopology (puncturedOpens ((M n 0).markImage A))]
    [∀ n, MeasurableSpace (puncturedOpens ((M n 0).markImage A))]
    [∀ n, BorelSpace (puncturedOpens ((M n 0).markImage A))]
    (r : ∀ n, puncturedOpens ((M n k).markImage A) → ℂ → ℂ)
    (hr : ∀ n, IsHolQuadDiff (r n)) (hrf : ∀ n, quadDiffNorm (r n) ≠ ⊤)
    (ν : ℝ → Measure (puncturedOpens ((M₀ k).markImage A)))
    (νLim : Measure (puncturedOpens ((M₀ k).markImage A))) [IsFiniteMeasure νLim]
    [νLim.InnerRegularCompactLTTop] {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    (e : ∀ n, ℂ → puncturedOpens ((M n 0).markImage A))
    (he : ∀ n z, z ∈ ball z₀ R₂ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z)
    (hei : ∀ n, InjOn (e n) (ball z₀ R₂))
    (heMeas : ∀ n, MeasurableSet (e n '' ball z₀ R₀))
    {a : ℝ} (ha : 0 < a) :
    let ψ (n : ℕ) := ((M₀ k).puncturedMarking A).symm.trans ((M n k).puncturedMarking A)
    let φ (n : ℕ) := ((M₀ 0).puncturedMarking A).symm.trans ((M n 0).puncturedMarking A)
    let V := puncturedRegularRayDomain f A M₀ k p₀ q
    let D (n : ℕ) := puncturedCompositeDomain f (M n) A k
    let G := puncturedCompMap f M₀ A k p₀
    let G' (n : ℕ) := puncturedCompMap f (M n) A k (p n)
    (∀ n, ν (t n) = Measure.map (ψ n).symm (quadAreaMeasure (r n))) →
    νLim Vᶜ = 0 →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B → ν t B ≤ νLim B + ε) →
    (∀ᶠ n in atTop, ENNReal.ofReal (2 * a) ≤ rayProjectedArea G V (ν (t n))
      ((φ n).symm '' (e n '' ball z₀ R₀))) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ b : ℂ → puncturedOpens ((M n k).markImage A),
      MapsTo b (ball z₀ R₂) (D n) ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G' n ∘ b) (e n) (ball z₀ R₂) ∧
      ε ≤ (quadAreaMeasure (r n)).real (b '' ball z₀ R₁) := by
  intro ψ φ V D G G' hν hExt hUniform hMass
  letI : T2Space (M₀ k).carrier := (M₀ k).marking.t2Space
  letI (n : ℕ) : T2Space (M n 0).carrier := (M n 0).marking.t2Space
  letI (n : ℕ) : Nonempty (puncturedOpens ((M n 0).markImage A)) := ⟨p n⟩
  obtain ⟨hV, hdG⟩ := puncturedRegularRayDomain_geometry hf hs hA hc₀ p₀ hq
  have hG : ContinuousOn G V := fun x hx => (hdG x hx).continuousAt.continuousWithinAt
  have hInj x (hx : x ∈ V) : ∃ U ∈ 𝓝 x, InjOn G U :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA hc₀ p₀ hx.1).2
  have hComm n x (hx : x ∈ V) : G' n (ψ n x) = φ n (G x) :=
    puncturedCompMap_comp_markings M₀ (M n) k p₀ (p n) x hx.1
  have hD (n : ℕ) : IsOpen (D n) :=
    (isOpen_compDomain hf A.finite_toSet.isClosed (M n) k).preimage continuous_subtype_val
  have hMap (n : ℕ) : MapsTo (ψ n) V (D n) := fun x hx =>
    (punctured_compDomain_mem_iff (f := f) M₀ (M n) k x).2 hx.1
  have hCov (n : ℕ) : IsCoveringMap (fun x : D n => G' n x) :=
    isCoveringMap_puncturedCompMap hf hs hA (M n) k (p n)
  have hG' (n : ℕ) x (hx : x ∈ D n) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G' n) x :=
    (puncturedCompMap_holomorphic_locallyInjective hf hs hA (hc n) (p n) hx).1.self_of_nhds
  obtain ⟨K, hKV, hK, t₀, hKmass⟩ :=
    exists_fixed_compact_from_uniform_measure_limit ν νLim hV.measurableSet hExt hUniform
      (ENNReal.ofReal_pos.2 ha)
  refine exists_eventual_inverse_sheets_with_uniform_area ψ φ hV.measurableSet hG hInj hComm hD
    hMap hCov hG' hr hrf h₀ h₁ h₂ e he hei heMeas ha ?_ ⟨K, hKV, hK, ?_⟩
  · filter_upwards [hMass] with n hn
    rw [← hν n]
    exact hn
  · filter_upwards [ht.eventually_ge_atTop t₀] with n hn
    rw [← hν n]
    exact hKmass (t n) hn

end Thurston