module

public import Thurston.Analysis.CalibratedActualRayLimit
public import Thurston.Foliation.ActualRayElapsedDistance
public import Thurston.Teichmuller.GeodesicRayCoordinates

@[expose] public section

/-! # Calibrated measures on the iterates of the marked pullback -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- At every depth, the actual pullback iterates form a marked
pullback chain. -/
theorem isPullbackChain_iterate_pb (h : PullbackHyp (A : Set S) f)
    (m : MarkedStructure S) (k : ℕ) : IsPullbackChain f (fun j => h.pb^[j] m) k := by
  intro j _
  change IsMarkedPullback f (h.pb^[j] m) (h.pb^[j + 1] m)
  rw [Function.iterate_succ_apply']
  exact h.isMarkedPullback_pb _

/-- The positive limiting area and uniform regional comparison apply
at a fixed depth of the actual iterates. The marked map supplies
both chains and countability of its marked fibres. -/
theorem exists_uniform_calibrated_pullback_measure
    (h : PullbackHyp (A : Set S) f)
    (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S) (k : ℕ)
    (p₀ : puncturedOpens (m₀.markImage A))
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    (r : ∀ t : ℝ≥0, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t : ℝ≥0, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans
      ((m t).puncturedMarking A)) q (r t) (teichRayParameter t))
    (hDist : ∀ s t, 0 ≤ s → s ≤ t →
      MarkedStructure.teichDist (A : Set S) (h.pb^[k] (m s)) (h.pb^[k] (m t)) ≤ t - s)
    (G : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hNorm : ∀ t, 0 ≤ t → normSq (h.pb^[k] (m t)) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hPositive : 0 < normSq (h.pb^[k] (m 0)) G)
    (η : ∀ t : ℝ≥0, AnnularFoliationRealisation G (h.pb^[k] (m t)))
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    [MeasurableSpace (puncturedOpens (m₀.markImage A))]
    [BorelSpace (puncturedOpens (m₀.markImage A))]
    [MeasurableSpace (puncturedOpens ((h.pb^[k] m₀).markImage A))]
    [BorelSpace (puncturedOpens ((h.pb^[k] m₀).markImage A))]
    [∀ t : ℝ≥0, MeasurableSpace (puncturedOpens ((m t).markImage A))]
    [∀ t : ℝ≥0, BorelSpace (puncturedOpens ((m t).markImage A))]
    [∀ t : ℝ≥0, MeasurableSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A))]
    [∀ t : ℝ≥0, BorelSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A))] :
    let M₀ := fun j => h.pb^[j] m₀
    let V := puncturedRegularRayDomain f A M₀ k p₀ q
    let H : puncturedOpens ((M₀ k).markImage A) → puncturedOpens (m₀.markImage A) :=
      puncturedCompMap f M₀ A k p₀
    let ψ (t : ℝ) := ((M₀ k).puncturedMarking A).symm.trans ((h.pb^[k] (m t.toNNReal)).puncturedMarking A)
    letI (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((h.pb^[k] (m t)).markImage A)) :=
      ((h.pb^[k] (m t)).puncturedMarking A).symm.secondCountableTopology
    let ν (t : ℝ) := rayReferenceArea (ψ t) (η t.toNNReal).q t
    let lam (t : ℝ) := rayProjectedArea H V (ν t)
    letI : Nonempty (puncturedOpens (m₀.markImage A)) := ⟨p₀⟩
    letI : SecondCountableTopology (puncturedOpens (m₀.markImage A)) :=
      (m₀.puncturedMarking A).symm.secondCountableTopology
    ∃ (E : ℝ) (νLim : Measure (puncturedOpens ((M₀ k).markImage A))),
      0 < E ∧ IsFiniteMeasure νLim ∧ νLim Vᶜ = 0 ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
        ν t B ≤ νLim B + ε ∧ νLim B ≤ ν t B + ε) ∧
      (let p (t : ℝ) := ((m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)) p₀
       let Q (t : ℝ) := (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) • r t.toNNReal
       Tendsto (fun t : ℝ => Real.exp (2 * t) * ((quadDiffNorm (η t.toNNReal).q).toReal -
         ∫ z in ψ t '' V,
           liftedQuadraticPhase (Q t) (η t.toNNReal).q
             (puncturedCompMap f (fun j => h.pb^[j] (m t.toNNReal)) A k (p t)) (ψ t '' V) z
             ∂quadAreaMeasure (η t.toNNReal).q)) atTop (𝓝 0)) ∧

      let lamLim := rayProjectedArea H V νLim
      lamLim univ = ENNReal.ofReal E ∧ lamLim ≪ quadAreaMeasure q ∧
      (∀ t, lam t ≪ quadAreaMeasure q) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B, MeasurableSet B →
        lamLim B ≤ lam t B + ε ∧ lam t B ≤ lamLim B + ε := by
  intro M₀ V H ψ ν lam
  let M (t : ℝ≥0) (j : ℕ) := h.pb^[j] (m t)
  let p (t : ℝ≥0) := ((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)) p₀
  letI (t : ℝ≥0) : Nonempty (puncturedOpens ((M t k).markImage A)) :=
    ⟨((m₀.puncturedMarking A).symm.trans ((M t k).puncturedMarking A)) p₀⟩
  letI : MeasurableSpace (puncturedOpens ((M₀ 0).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens (m₀.markImage A)))
  letI : BorelSpace (puncturedOpens ((M₀ 0).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens (m₀.markImage A)))
  letI (t : ℝ≥0) : MeasurableSpace (puncturedOpens ((M t 0).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((m t).markImage A)))
  letI (t : ℝ≥0) : BorelSpace (puncturedOpens ((M t 0).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((m t).markImage A)))
  letI : SecondCountableTopology (puncturedOpens ((M₀ 0).markImage A)) :=
    (m₀.puncturedMarking A).symm.secondCountableTopology
  letI (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((M t 0).markImage A)) :=
    ((m t).puncturedMarking A).symm.secondCountableTopology
  letI (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((M t k).markImage A)) :=
    ((M t k).puncturedMarking A).symm.secondCountableTopology
  have hcount := countable_source_inter_preimage_of_isOpenMap A.finite_toSet.countable
    h.isOpenMap (h.isMarkedPullback_pb m₀)
  obtain ⟨E, νLim, hE, hFin, hExt, -, hUniform, hDefect, hMass, hAC, hEachAC, hProject⟩ :=
    exists_calibrated_actual_ray_limit h.continuous h.singularValues h.forward hcount M
      (isPullbackChain_iterate_pb h m₀ k) (fun t => isPullbackChain_iterate_pb h (m t) k)
      p₀ p r (fun t => teichRayParameter t) hT
      (fun t => stretch_teichRayParameter t.2)
      (fun s t hst => hDist s t s.2 hst) G hC
      (fun t => hNorm t t.2) hPositive η
  exact ⟨E, νLim, hE, hFin, hExt, hUniform, hDefect, hMass, hAC, hEachAC, hProject⟩

end Thurston

