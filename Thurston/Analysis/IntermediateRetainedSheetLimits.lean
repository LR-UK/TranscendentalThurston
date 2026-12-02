module

public import Thurston.Analysis.IntermediateMarkedSheetBounds

@[expose] public section

/-! # Area and alignment limits on the actual intermediate marked sheets -/

open Set Filter Function Metric Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A definite-area deepest sheet retains area at any intermediate
level. The total angular loss tending to zero also gives local
alignment on every smaller disc at that level. -/
theorem intermediate_sheet_limits_of_marked_ray_defect
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → ℕ → MarkedStructure S) {j k : ℕ} (hM : ∀ n, IsPullbackChain f (M n) (j + k))
    (p₀ : ∀ n, puncturedOpens ((M n 0).markImage A)) (pⱼ : ∀ n, puncturedOpens ((M n j).markImage A))
    [∀ n, SecondCountableTopology (puncturedOpens ((M n 0).markImage A))]
    [∀ n, SecondCountableTopology (puncturedOpens ((M n j).markImage A))]
    [∀ n, SecondCountableTopology (puncturedOpens ((M n (j + k)).markImage A))]
    [∀ n, Nonempty (puncturedOpens ((M n (j + k)).markImage A))]
    [∀ n, MeasurableSpace (puncturedOpens ((M n 0).markImage A))]
    [∀ n, BorelSpace (puncturedOpens ((M n 0).markImage A))]
    [∀ n, MeasurableSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n, BorelSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n, MeasurableSpace (puncturedOpens ((M n (j + k)).markImage A))]
    [∀ n, BorelSpace (puncturedOpens ((M n (j + k)).markImage A))]
    (q : ∀ n, puncturedOpens ((M n 0).markImage A) → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (r : ∀ n, puncturedOpens ((M n (j + k)).markImage A) → ℂ → ℂ)
    (hr : ∀ n, IsHolQuadDiff (r n)) (hFin : ∀ n, quadDiffNorm (r n) ≠ ⊤)
    (b : ∀ n, ℂ → puncturedOpens ((M n (j + k)).markImage A))
    (e : ∀ n, ℂ → puncturedOpens ((M n 0).markImage A))
    {U W : Set ℂ} (hU : IsOpen U) (hW : MeasurableSet W) (hWU : W ⊆ U)
    (hb : ∀ n z, z ∈ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b n) z)
    (he : ∀ n z, z ∈ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z)
    (hB : ∀ n, MapsTo (b n) U (puncturedCompositeDomain f (M n) A (j + k)))
    (hProj : ∀ n, EqOn (puncturedCompMap f (M n) A (j + k) (p₀ n) ∘ b n) (e n) U)
    (hei : ∀ n, InjOn (e n) U) {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (r n)).real (b n '' W)) :
    let P (n : ℕ) := puncturedCompMap f (M n) A (j + k) (p₀ n)
    let V (n : ℕ) := puncturedRegularRayDomain f A (M n) (j + k) (p₀ n) (q n)
    let δ (n : ℕ) := (quadDiffNorm (r n)).toReal -
      ∫ y in V n, liftedQuadraticPhase (q n) (r n) (P n) (V n) y ∂quadAreaMeasure (r n)
    let G (n : ℕ) := puncturedCompMap f (fun l => M n (j + l)) A k (pⱼ n)
    let a (n : ℕ) := G n ∘ b n
    let s (n : ℕ) := pushforwardQD (r n) (G n) (puncturedCompositeDomain f (fun l => M n (j + l)) A k)
    Tendsto δ atTop (𝓝 0) →
      (∀ n, IsHolQuadDiff (s n) ∧ quadDiffNorm (s n) ≤ quadDiffNorm (r n) ∧
        MapsTo (a n) U (puncturedCompositeDomain f (M n) A j) ∧
        (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a n) z) ∧ InjOn (a n) U ∧
        EqOn (puncturedCompMap f (M n) A j (p₀ n) ∘ a n) (e n) U) ∧
      (∀ᶠ n in atTop, ε / 2 ≤ (quadAreaMeasure (s n)).real (a n '' W)) ∧
      ∀ T : Set ℂ, MeasurableSet T → T ⊆ U →
        Tendsto (fun n => ∫ z in T, ‖pbQD (s n) (a n) z z‖ -
          quadraticProjection (pbQD (q n) (e n) z z) (pbQD (s n) (a n) z z)) atTop (𝓝 0) := by
  intro P V δ G a s hδ
  have hEst (T : Set ℂ) (hT : MeasurableSet T) (hTU : T ⊆ U) (n : ℕ) :=
    projected_marked_sheet_area_and_angular_bounds hf hs hA (hM n)
      (p₀ n) (pⱼ n) (hq n) (hr n) (hFin n) hU hT hTU (hb n) (he n) (hB n) (hProj n) (hei n)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨hS, hN, -, -⟩ := intermediate_marked_angular_defect_le hf hs hA (hM n)
      (p₀ n) (pⱼ n) (hq n) (hr n) (hFin n)
    obtain ⟨-, hMap, hInj, hP, hHol⟩ := puncturedCompMap_intermediate_inverse_sheet hf hs hA
      (hM n) (p₀ n) (pⱼ n) (hb n) (hB n) (hProj n) (hei n)
    exact ⟨hS, hN, hMap, hHol, hInj, hP⟩
  · have hD : ∀ᶠ n in atTop, δ n < ε / 2 :=
      hδ.eventually_lt_const (half_pos hε)
    filter_upwards [hMass, hD] with n hMass' hD'
    have h := (hEst W hW hWU n).1
    change (quadAreaMeasure (r n)).real (b n '' W) ≤ (quadAreaMeasure (s n)).real (a n '' W) + δ n at h
    linarith
  · intro T hT hTU
    exact squeeze_zero' (Eventually.of_forall fun n => (hEst T hT hTU n).2.1)
      (Eventually.of_forall fun n => (hEst T hT hTU n).2.2) hδ

end Thurston

