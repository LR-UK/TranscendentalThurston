module

public import Thurston.Levy.PositiveMarkedStableChart
public import Thurston.Analysis.ActualBufferedSheetChoice

@[expose] public section

/-! # The actual retained inverse sheet over the selected stable compact chart -/

open Set Filter Function Metric Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

universe u

/-- The same chosen stable chart has definite base area and an
actual deepest inverse sheet of definite area, on one subsequence
of the original marked ray. -/
theorem exists_actual_retained_sheet_on_positive_stable_compact
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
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
    (μ : Measure (puncturedOpens ((M₀ 0).markImage A))) [SigmaFinite μ]
    (μ' : ∀ n, Measure (puncturedOpens ((M n 0).markImage A)))
    (K : ℕ → Set (puncturedOpens ((M₀ 0).markImage A))) {a : ℝ≥0∞} :
    let X (n : ℕ) := puncturedOpens ((M n 0).markImage A)
    let φ (n : ℕ) := ((M₀ 0).puncturedMarking A).symm.trans ((M n 0).puncturedMarking A)
    let ψ (n : ℕ) := ((M₀ k).puncturedMarking A).symm.trans ((M n k).puncturedMarking A)
    let V := puncturedRegularRayDomain f A M₀ k p₀ q
    let H := puncturedCompMap f M₀ A k p₀
    let lam (s : ℝ) := rayProjectedArea H V (ν s)
    let lamLim := rayProjectedArea H V νLim
    (∀ n, ν (t n) = Measure.map (ψ n).symm (quadAreaMeasure (r n))) →
    νLim Vᶜ = 0 → lamLim ≪ μ →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ B, MeasurableSet B → ν s B ≤ νLim B + ε) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ B, MeasurableSet B → lam s B ≤ lamLim B + ε) →
    (∀ n, Measure.map (φ n).symm (μ' n) = μ) →
    (∀ᶠ n in atTop, a ≤ lam (t n) (K n)) → 0 < a →
    ∀ G : StableCompactComponents.{u, u} (fun n => φ n '' K n),
      letI := G.topo
      letI := G.charts
      letI := G.complex
      ∃ (j : Fin G.count) (x : G.compactPart j) (σ : ℕ → ℕ) (hσ : StrictMono σ)
        (hIn : ∀ n, (x : G.B j) ∈ ((G.places j).alongSubsequence σ hσ).core n)
        (ε a₀ : ℝ),
        let E := ((G.places j).alongSubsequence σ hσ).rebase hIn
        let c := chartAt ℂ (x : G.B j) x
        let R := E.radius x
        StableComponentEnds E (G.ends j) ∧ 0 < ε ∧ 0 < a₀ ∧
        (∀ n, (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart n x) z) ∧
          InjOn (E.chart n x) (ball c R) ∧ E.chart n x c = E.place n ⟨x, E.base_mem n⟩) ∧
        (∀ᶠ n in atTop, ENNReal.ofReal a₀ ≤ μ' (σ n) (E.chart n x '' ball c (3 * R / 4))) ∧
        ∀ᶠ n in atTop, ∃ b : ℂ → puncturedOpens ((M (σ n) k).markImage A),
          MapsTo b (ball c R) (puncturedCompositeDomain f (M (σ n)) A k) ∧
          InjOn b (ball c R) ∧
          (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
          EqOn (puncturedCompMap f (M (σ n)) A k (p (σ n)) ∘ b) (E.chart n x) (ball c R) ∧
          ε ≤ (quadAreaMeasure (r (σ n))).real (b '' ball c (7 * R / 8)) := by
  intro X φ ψ V H lam lamLim hν hZero hAC hUnif hUnifP hArea hMass ha G
  let := G.topo
  let := G.charts
  let := G.complex
  let (n : ℕ) : T2Space (M n 0).carrier := (M n 0).marking.t2Space
  let : IsFiniteMeasure lamLim := (νLim.restrict V).isFiniteMeasure_map H
  obtain ⟨j, x, σ, hσ, hIn, b, a₀, hEnds, hb, ha₀, hChart, hArea'⟩ :=
    exists_positive_normalized_chart_on_marked_ray φ t ht K G lam lamLim μ hAC hUnifP μ' hArea ha hMass
  let E := ((G.places j).alongSubsequence σ hσ).rebase hIn
  let c := chartAt ℂ (x : G.B j) x
  let R := E.radius x
  have hR : 0 < R := E.radius_pos x
  have hPos : ∀ᶠ n in atTop, ENNReal.ofReal (2 * (b / 2)) ≤
      lam (t (σ n)) ((φ (σ n)).symm '' (E.chart n x '' ball c (3 * R / 4))) := by
    apply Eventually.of_forall
    intro n
    rw [show 2 * (b / 2) = b by ring]
    exact (hChart n).2.2.2.1
  let T := M ∘ σ
  let (n : ℕ) : SecondCountableTopology (puncturedOpens ((T n k).markImage A)) :=
    inferInstanceAs (SecondCountableTopology (puncturedOpens ((M (σ n) k).markImage A)))
  let (n : ℕ) : Nonempty (puncturedOpens ((T n k).markImage A)) :=
    inferInstanceAs (Nonempty (puncturedOpens ((M (σ n) k).markImage A)))
  let (n : ℕ) : MeasurableSpace (puncturedOpens ((T n k).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((M (σ n) k).markImage A)))
  let (n : ℕ) : BorelSpace (puncturedOpens ((T n k).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((M (σ n) k).markImage A)))
  let (n : ℕ) : SecondCountableTopology (puncturedOpens ((T n 0).markImage A)) :=
    inferInstanceAs (SecondCountableTopology (puncturedOpens ((M (σ n) 0).markImage A)))
  let (n : ℕ) : MeasurableSpace (puncturedOpens ((T n 0).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((M (σ n) 0).markImage A)))
  let (n : ℕ) : BorelSpace (puncturedOpens ((T n 0).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((M (σ n) 0).markImage A)))
  obtain ⟨ε, hε, hB⟩ := exists_actual_buffered_sheet_of_projected_positive_chart hf hs hA hc₀
    T (fun n => hc (σ n)) p₀ (fun n => p (σ n)) hq (fun n => r (σ n))
    (fun n => hr (σ n)) (fun n => hrf (σ n)) ν νLim (ht.comp hσ.tendsto_atTop)
    (z₀ := c) (R₀ := 3 * R / 4) (R₁ := 7 * R / 8) (R₂ := R)
    (by linarith) (by linarith) (by linarith) (fun n => E.chart n x)
    (fun n => (hChart n).1) (fun n => (hChart n).2.1) (fun n => (hChart n).2.2.1)
    (half_pos hb) (fun n => hν (σ n)) hZero hUnif hPos
  exact ⟨j, x, σ, hσ, hIn, ε, a₀, hEnds, hε, ha₀,
    (fun n => ⟨(hChart n).1, (hChart n).2.1, (hChart n).2.2.2.2⟩), hArea', hB⟩

end Thurston

