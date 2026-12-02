module

public import Thurston.Levy.MarkedRegularTowerCoherence
public import Thurston.Analysis.IntermediateRetainedSheetLimits
public import Thurston.Analysis.BufferedSheetOpenDomain

@[expose] public section

/-! # The retained sheet estimates on the open regular intermediate covers -/

open Set Filter Function Metric Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The restriction to the actual regular cover preserves the positive
area, local angular estimates, and the precise projected sheet. -/
theorem intermediate_open_sheet_limits_of_marked_ray_defect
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
    (hMass : ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (r n)).real (b n '' W))
    (b' : ∀ n, ℂ → puncturedCompositeOpen (A := A) hf (M n) (j + k))
    (hb' : ∀ n z, z ∈ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b' n) z)
    (hbEq : ∀ n, EqOn ((Subtype.val : puncturedCompositeOpen (A := A) hf (M n) (j + k) → _) ∘ b' n)
      (b n) U)
    [∀ n, MeasurableSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    [∀ n, BorelSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    [∀ n, Nonempty (puncturedCompositeOpen (A := A) hf (M n) j)] :
    let P (n : ℕ) := puncturedCompMap f (M n) A (j + k) (p₀ n)
    let V (n : ℕ) := puncturedRegularRayDomain f A (M n) (j + k) (p₀ n) (q n)
    let δ (n : ℕ) := (quadDiffNorm (r n)).toReal -
      ∫ y in V n, liftedQuadraticPhase (q n) (r n) (P n) (V n) y ∂quadAreaMeasure (r n)
    let G (n : ℕ) := puncturedCompMap f (fun l => M n (j + l)) A k (pⱼ n)
    let s (n : ℕ) := pushforwardQD (r n) (G n) (puncturedCompositeDomain f (fun l => M n (j + l)) A k)
    let Y (n : ℕ) := puncturedCompositeOpen (A := A) hf (M n) j
    let a (n : ℕ) := markedPuncturedIterateBetween hf hs hA (M n) (Nat.le_add_right j k) ∘ b' n
    let s' (n : ℕ) := liftQDHol (s n) (Subtype.val : Y n → _)
    Tendsto δ atTop (𝓝 0) →
      (∀ n, IsHolQuadDiff (s' n) ∧ quadDiffNorm (s' n) ≤ quadDiffNorm (r n) ∧
        (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a n) z) ∧ InjOn (a n) U ∧
        EqOn ((fun y : Y n => puncturedCompMap f (M n) A j (p₀ n) y) ∘ a n) (e n) U) ∧
      (∀ᶠ n in atTop, ε / 2 ≤ (quadAreaMeasure (s' n)).real (a n '' W)) ∧
      (∀ T : Set ℂ, MeasurableSet T → T ⊆ U →
        Tendsto (fun n => ∫ z in T, ‖pbQD (s' n) (a n) z z‖ -
          quadraticProjection (pbQD (q n) (e n) z z) (pbQD (s' n) (a n) z z)) atTop (𝓝 0)) ∧
      ∀ n, IsHolQuadDiff (s n) ∧ quadDiffNorm (s n) ≤ quadDiffNorm (r n) := by
  intro P V δ G s Y a s' hδ
  obtain ⟨hS, hArea, hLoss⟩ := intermediate_sheet_limits_of_marked_ray_defect hf hs hA M hM
    p₀ pⱼ q hq r hr hFin b e hU hW hWU hb he hB hProj hei hε hMass hδ
  let (n : ℕ) : Nonempty (puncturedOpens ((M n j).markImage A)) := ⟨pⱼ n⟩
  let c (n : ℕ) := G n ∘ b n
  let incl (n : ℕ) : Y n → puncturedOpens ((M n j).markImage A) := Subtype.val
  have hIncl (n : ℕ) (y : Y n) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (incl n) y :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hEq (n : ℕ) : EqOn (incl n ∘ a n) (c n) U := by
    intro z hz
    change (markedPuncturedIterateBetween hf hs hA (M n) (Nat.le_add_right j k) (b' n z) :
      puncturedOpens ((M n j).markImage A)) = G n (b n z)
    rw [coe_markedPuncturedIterateBetween_add hf hs hA (M n) j k (p₀ n) (pⱼ n)]
    exact congrArg (G n) (hbEq n hz)
  have hHol (n : ℕ) (z : ℂ) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a n) z :=
    (mdifferentiable_markedPuncturedIterateBetween hf hs hA (Nat.le_add_right j k) (hM n) (p₀ n)
      (b' n z)).comp z (hb' n z hz)
  have hInj (n : ℕ) : InjOn (a n) U := fun x hx y hy h =>
    (hS n).2.2.2.2.1 hx hy (((hEq n hx).symm.trans (congrArg (incl n) h)).trans (hEq n hy))
  have hTrans (n : ℕ) := buffered_sheet_restriction_coefficients_and_area hU (a n) (c n)
    (hHol n) (hInj n) (hEq n) (hS n).2.2.2.1 (hS n).2.2.2.2.1 (s n) (hS n).1
  refine ⟨?_, ?_, ?_, fun n => ⟨(hS n).1, (hS n).2.1⟩⟩
  · intro n
    refine ⟨isHolQuadDiff_liftQDHol (hS n).1 (hIncl n),
      (quadDiffNorm_liftQDHol_le (hS n).1 (hIncl n) Subtype.val_injective).trans (hS n).2.1,
      hHol n, hInj n, fun z hz => ?_⟩
    change puncturedCompMap f (M n) A j (p₀ n) ((incl n ∘ a n) z) = e n z
    rw [hEq n hz]
    exact (hS n).2.2.2.2.2 hz
  · filter_upwards [hArea] with n hn
    change ε / 2 ≤ (quadAreaMeasure (s' n) (a n '' W)).toReal
    rw [(hTrans n).2 W hW hWU]
    exact hn
  · intro T hT hTU
    apply (hLoss T hT hTU).congr'
    exact Eventually.of_forall fun n => setIntegral_congr_fun hT fun z hz => by rw [(hTrans n).1 z (hTU hz)]

end Thurston

