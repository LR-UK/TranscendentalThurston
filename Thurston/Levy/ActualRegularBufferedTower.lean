module

public import Thurston.Analysis.IntermediateOpenSheetLimits
public import Thurston.Levy.RetainedBufferedStableTower

@[expose] public section

/-! # The intermediate charts and differentials on the actual regular covering tower -/

open Set Filter Function Metric Topology MeasureTheory SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A selected actual deepest inverse sheet gives compatible based
charts and rescaled differentials in every earlier regular cover. -/
theorem exists_actual_marked_regular_buffered_tower
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → ℕ → MarkedStructure S) (k : ℕ) (hM : ∀ n, IsPullbackChain f (M n) k)
    (x : ∀ n j, puncturedOpens ((M n j).markImage A))
    [∀ n j, SecondCountableTopology (puncturedOpens ((M n j).markImage A))]
    [∀ n j, Nonempty (puncturedOpens ((M n j).markImage A))]
    [∀ n j, MeasurableSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n j, BorelSpace (puncturedOpens ((M n j).markImage A))]
    [∀ n j, MeasurableSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    [∀ n j, BorelSpace (puncturedCompositeOpen (A := A) hf (M n) j)]
    (q : ∀ n, puncturedOpens ((M n 0).markImage A) → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (zeta : ∀ n, puncturedOpens ((M n k).markImage A) → ℂ → ℂ)
    (hζ : ∀ n, IsHolQuadDiff (zeta n)) (hζf : ∀ n, quadDiffNorm (zeta n) ≠ ⊤)
    (b : ∀ n, ℂ → puncturedOpens ((M n k).markImage A))
    (e : ∀ n, ℂ → puncturedOpens ((M n 0).markImage A))
    {U W : Set ℂ} (hU : IsOpen U) (hW : MeasurableSet W) (hWU : W ⊆ U)
    {c : ℂ} (hc : c ∈ U)
    (hb : ∀ n z, z ∈ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b n) z)
    (hbi : ∀ n, InjOn (b n) U)
    (he : ∀ n z, z ∈ U → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z)
    (hB : ∀ n, MapsTo (b n) U (puncturedCompositeDomain f (M n) A k))
    (hProj : ∀ n, EqOn (puncturedCompMap f (M n) A k (x n 0) ∘ b n) (e n) U)
    (hei : ∀ n, InjOn (e n) U) {ε : ℝ} (hε : 0 < ε)
    (hMass : ∀ᶠ n in atTop, ε ≤ (quadAreaMeasure (zeta n)).real (b n '' W)) :
    let P (n : ℕ) := puncturedCompMap f (M n) A k (x n 0)
    let V (n : ℕ) := puncturedRegularRayDomain f A (M n) k (x n 0) (q n)
    let δ (n : ℕ) := (quadDiffNorm (zeta n)).toReal -
      ∫ y in V n, liftedQuadraticPhase (q n) (zeta n) (P n) (V n) y ∂quadAreaMeasure (zeta n)
    let J := Set.Iic k
    let Y (j : J) (n : ℕ) := puncturedCompositeOpen (A := A) hf (M n) j
    let π (j : J) (n : ℕ) (y : Y j n) := puncturedCompMap f (M n) A j (x n 0) y
    let T (n : ℕ) {i j : J} (h : i ≤ j) : C(Y j n, Y i n) :=
      markedPuncturedIterateBetween hf hs hA (M n) h
    letI (j : J) (n : ℕ) : Nonempty (Y j n) :=
      ⟨T n (i := j) (j := (⟨k, show k ≤ k from le_rfl⟩ : J)) j.2 ⟨b n c, hB n hc⟩⟩
    Tendsto δ atTop (𝓝 0) →
      ∃ (η : ∀ j n, Y j n → ℂ → ℂ) (s : ∀ j n, ℂ → Y j n)
        (a : ∀ j n, π j n ⁻¹' {e n c})
        (ξ : ∀ (j : J) n, puncturedOpens ((M n j).markImage A) → ℂ → ℂ),
        (∀ n {i j : J} (h : i ≤ j), T n h (a j n) = (a i n : Y i n)) ∧
        (∀ j n, IsHolQuadDiff (η j n) ∧ quadDiffNorm (η j n) ≤ quadDiffNorm (zeta n) ∧
          s j n c = (a j n : Y j n) ∧
          (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s j n) z) ∧
          InjOn (s j n) U ∧ EqOn (π j n ∘ s j n) (e n) U) ∧
        (∀ j, ∀ᶠ n in atTop, ε / 2 ≤ (quadAreaMeasure (η j n)).real (s j n '' W)) ∧
        (∀ j (D : Set ℂ), MeasurableSet D → D ⊆ U →
          Tendsto (fun n => ∫ z in D, ‖pbQD (η j n) (s j n) z z‖ -
            quadraticProjection (pbQD (q n) (e n) z z) (pbQD (η j n) (s j n) z z)) atTop (𝓝 0)) ∧
        ∀ j n, IsHolQuadDiff (ξ j n) ∧ quadDiffNorm (ξ j n) ≤ quadDiffNorm (zeta n) ∧
          η j n = liftQDHol (ξ j n) (Subtype.val : Y j n → _) := by
  intro P V δ J Y π T hδ
  let hNE (j : J) (n : ℕ) : Nonempty (Y j n) :=
    ⟨T n (i := j) (j := (⟨k, show k ≤ k from le_rfl⟩ : J)) j.2 ⟨b n c, hB n hc⟩⟩
  let (j : J) (n : ℕ) : Nonempty (Y j n) := hNE j n
  let (n j : ℕ) : T2Space (M n j).carrier := (M n j).marking.t2Space
  let (n j : ℕ) : Nonempty (puncturedOpens ((M n j).markImage A)) := ⟨x n j⟩
  let (n j : ℕ) : SecondCountableTopology (puncturedOpens ((M n j).markImage A)) :=
    ((M n j).puncturedMarking A).symm.secondCountableTopology
  let D (n : ℕ) := puncturedCompositeOpen (A := A) hf (M n) k
  let d (n : ℕ) : D n := ⟨b n c, hB n hc⟩
  have hLift (n : ℕ) := exists_buffered_sheet_in_open (D n) (d n) hU (b n) (hB n) (hb n) (hbi n)
  choose b' hb' _ hEq _ using hLift
  have hData (j : ℕ) (hj : j ≤ k) := by
    let (n : ℕ) : Nonempty (puncturedCompositeOpen (A := A) hf (M n) j) := hNE ⟨j, hj⟩ n
    exact (show ∃ (η : ∀ n, puncturedCompositeOpen (A := A) hf (M n) j → ℂ → ℂ)
      (ξ : ∀ n, puncturedOpens ((M n j).markImage A) → ℂ → ℂ),
      let s (n : ℕ) := markedPuncturedIterateBetween hf hs hA (M n) hj ∘ b' n
      (∀ n, IsHolQuadDiff (η n) ∧ quadDiffNorm (η n) ≤ quadDiffNorm (zeta n) ∧
        (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s n) z) ∧ InjOn (s n) U ∧
        EqOn ((fun y : puncturedCompositeOpen (A := A) hf (M n) j =>
          puncturedCompMap f (M n) A j (x n 0) y) ∘ s n) (e n) U) ∧
      (∀ᶠ n in atTop, ε / 2 ≤ (quadAreaMeasure (η n)).real (s n '' W)) ∧
      (∀ D : Set ℂ, MeasurableSet D → D ⊆ U →
        Tendsto (fun n => ∫ z in D, ‖pbQD (η n) (s n) z z‖ -
          quadraticProjection (pbQD (q n) (e n) z z) (pbQD (η n) (s n) z z)) atTop (𝓝 0)) ∧
      ∀ n, IsHolQuadDiff (ξ n) ∧ quadDiffNorm (ξ n) ≤ quadDiffNorm (zeta n) ∧
        η n = liftQDHol (ξ n) (Subtype.val : puncturedCompositeOpen (A := A) hf (M n) j → _) from by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
      let (n : ℕ) : Nonempty (puncturedCompositeOpen (A := A) hf (M n) j) :=
        ⟨markedPuncturedIterateBetween hf hs hA (M n) hj (b' n c)⟩
      have h := intermediate_open_sheet_limits_of_marked_ray_defect hf hs hA M hM
        (fun n => x n 0) (fun n => x n j) q hq zeta hζ hζf b e hU hW hWU hb he hB hProj hei hε hMass
        b' hb' hEq hδ
      exact ⟨_, _, h.1, h.2.1, h.2.2.1, fun n => ⟨(h.2.2.2 n).1, (h.2.2.2 n).2, rfl⟩⟩)
  choose η ξ hη hηMass hLoss hξ using fun j : J => hData j j.2
  let s (j : J) (n : ℕ) : ℂ → Y j n := T n (i := j) (j := (⟨k, show k ≤ k from le_rfl⟩ : J)) j.2 ∘ b' n
  let a (j : J) (n : ℕ) : π j n ⁻¹' {e n c} :=
    ⟨s j n c, (hη j n).2.2.2.2 hc⟩
  refine ⟨η, s, a, ξ, ?_, ?_, hηMass, hLoss, hξ⟩
  · intro n i j h
    exact congrFun (congrArg DFunLike.coe (markedPuncturedIterateBetween_comp hf hs hA (M n) h j.2)) (b' n c)
  · intro j n
    obtain ⟨hH, hN, hD, hI, hE⟩ := hη j n
    exact ⟨hH, hN, rfl, hD, hI, hE⟩

end Thurston

