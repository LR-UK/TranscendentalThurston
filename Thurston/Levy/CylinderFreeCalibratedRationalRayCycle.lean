module

public import Thurston.Levy.CalibratedRetainedRayChart
public import Thurston.Levy.RetainedStableRationalRayCycle

@[expose] public section

/-! # The cylinder-free branch of the rational Thurston theorem -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics TauCeti
open scoped ContDiff Manifold ENNReal NNReal Classical
noncomputable section
namespace Thurston

universe u

set_option maxHeartbeats 2000000 in
/-- The cylinder-free marked ray produces a Lévy cycle. The
classical inputs are the surface degeneration geometry, the measured
foliation calibrations, and the flat length and boundary formulas. -/
theorem hasLevyCycle_of_cylinderFree_calibrated_marked_rational_ray
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {d : ℕ}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0) (hthree : ¬ (0 = 0 ∧ A.card = 3))
    (h : PullbackHyp (A : Set S) f)
    (mDepth : ℕ) (hTotal : Continuous f.totalize) (hForward : MapsTo f.totalize (A : Set S) (A : Set S))
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hCov : IsCoveringMapOn (f.totalize^[mDepth]) ((A : Set S)ᶜ))
    (hFin : ∀ y, (f.totalize ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f.totalize^[mDepth] x = a ∧ UnramifiedAlong f.totalize e mDepth x)
    (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (hunit : quadDiffNorm q = 1)
    (r : ∀ t : ℝ≥0, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t : ℝ≥0, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans
      ((m t).puncturedMarking A)) q (r t) (teichRayParameter t))
    (hDist : ∀ j s t, 0 ≤ s → s ≤ t →
      MarkedStructure.teichDist (A : Set S) (h.pb^[j] (m s)) (h.pb^[j] (m t)) ≤ t - s)
    (G F : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hNorm : ∀ j t, 0 ≤ t → normSq (h.pb^[j] (m t)) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hPositive : ∀ j, 0 < normSq (h.pb^[j] (m 0)) G)
    (hF : normSq m₀ F ≠ ⊤)
    (hCal : ∀ m' : MarkedStructure S, Nonempty (AnnularFoliationRealisation G m'))
    (hPack : CurveClassPackingBound A d)
    (hAngle : ∀ t : ℝ≥0, ∀ v : ℂ, ‖v‖ = 1 →
      FlatDiscAngleFormula (v • ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t)))
    (hBands : ∀ t : ℝ≥0, HasConformalBandsBetweenFlatCores ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t))
    (hLength : ∀ t : ℝ≥0, HasRegularRayLengthBound (m t)
      ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t) t G F)
    (hIndex : ∀ m' : MarkedStructure S, HasBorderedQuadraticIndex m'.carrier)
    (hGeom : let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ (StableMarkedCompactParts.{u} φ) (t ∘ σ))) :
    HasLevyCycle h.forward := by
  let D := A.card - 2
  let N := d * (1 + Nat.log 2 D)
  let k := N + mDepth
  let M (t : ℝ) (j : ℕ) := h.pb^[j] (m t.toNNReal)
  let ref (j : ℕ) := h.pb^[j] (m 0)
  let x₀ := exists_isHoloDiscCover_marked m₀ hg hex
  obtain ⟨π₀, hπ₀⟩ := x₀
  let p₀ : puncturedOpens (m₀.markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  let x (t : ℝ) (j : ℕ) := ((m₀.puncturedMarking A).symm.trans ((M t j).puncturedMarking A)) p₀
  let η (t : ℝ≥0) : AnnularFoliationRealisation G (h.pb^[k] (m t)) := Classical.choice (hCal _)
  let Q (t : ℝ) := (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) • r t.toNNReal
  let ζ (t : ℝ) := (Real.exp (2 * t) : ℂ) • (η t.toNNReal).q
  let : MeasurableSpace (puncturedOpens A) := borel _
  let : BorelSpace (puncturedOpens A) := ⟨rfl⟩
  let : MeasurableSpace (puncturedOpens (m₀.markImage A)) := borel _
  let : BorelSpace (puncturedOpens (m₀.markImage A)) := ⟨rfl⟩
  let : MeasurableSpace (puncturedOpens ((h.pb^[k] m₀).markImage A)) := borel _
  let : BorelSpace (puncturedOpens ((h.pb^[k] m₀).markImage A)) := ⟨rfl⟩
  let (t : ℝ≥0) : MeasurableSpace (puncturedOpens ((m t).markImage A)) := borel _
  let (t : ℝ≥0) : BorelSpace (puncturedOpens ((m t).markImage A)) := ⟨rfl⟩
  let (t : ℝ≥0) : MeasurableSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A)) := borel _
  let (t : ℝ≥0) : BorelSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A)) := ⟨rfl⟩
  let (t : ℝ) (j : ℕ) : Nonempty (puncturedOpens ((M t j).markImage A)) := ⟨x t j⟩
  let (t : ℝ) (j : ℕ) : SecondCountableTopology (puncturedOpens ((M t j).markImage A)) :=
    ((M t j).puncturedMarking A).symm.secondCountableTopology
  let (t : ℝ) (j : ℕ) : MeasurableSpace (puncturedOpens ((M t j).markImage A)) := borel _
  let (t : ℝ) (j : ℕ) : BorelSpace (puncturedOpens ((M t j).markImage A)) := ⟨rfl⟩
  have hQ (t : ℝ) : IsHolQuadDiff (Q t) := (holQuadDiffSubmodule _).smul_mem _ (hT t.toNNReal).terminal
  have hζ (t : ℝ) : IsHolQuadDiff (ζ t) := (holQuadDiffSubmodule _).smul_mem _ (η t.toNNReal).holomorphic
  obtain ⟨R, hζnorm, hQnorm, hLoss⟩ := exists_retained_stable_ray_chart_of_calibration
    hg hex hthree h m₀ m k p₀ hNo hunit r hT (hDist k) G hC (hNorm k) (hPositive k) η
    (K₀ := 2) (by norm_num) hPack hAngle hBands hGeom
  have hMR (t : ℝ) : IsPullbackChain f (M t) k := isPullbackChain_iterate_pb h (m t.toNNReal) k
  have hLen (t : ℝ) (ht : 0 ≤ t) : HasRegularRayLengthBound (M t 0) (Q t) t G F := by
    have hLen' : HasRegularRayLengthBound (M t 0) (Q t) (t.toNNReal : ℝ) G F :=
      hLength t.toNNReal
    exact Eq.mp (congrArg (fun s : ℝ => HasRegularRayLengthBound (M t 0) (Q t) s G F)
      (Real.coe_toNNReal t ht)) hLen'
  have hD (t : ℝ) (ht : 0 ≤ t) (j : ℕ) : MarkedStructure.teichDist (A : Set S) (M t j) (ref j) ≤ t := by
    change MarkedStructure.teichDist (A : Set S) (h.pb^[j] (m t.toNNReal)) (h.pb^[j] (m 0)) ≤ t
    rw [MarkedStructure.teichDist_comm, Real.coe_toNNReal _ ht]
    simpa only [sub_zero] using hDist j 0 t le_rfl ht
  have hV (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
      normSq (M t j) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))) := by
    change normSq (h.pb^[j] (m t.toNNReal)) G ≤ _
    rw [Real.coe_toNNReal _ ht]
    exact hNorm j t ht
  have hH (j : ℕ) : normSq (ref j) F ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) (normSq_le_exp_teichDist (ref j) m₀ F)
  exact hasLevyCycle_of_retained_stable_marked_rational_ray hg hex hthree h mDepth hTotal hForward
    e hLocal hCov hFin hFour hPack
    M ref x G F hC Q hQ hLen hD hV hH (fun t j => hIndex (M t j))
    k rfl hMR ζ hζ R hζnorm hQnorm hLoss

end Thurston
