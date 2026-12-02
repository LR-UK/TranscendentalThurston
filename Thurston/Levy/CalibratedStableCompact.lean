module

public import Thurston.Analysis.CalibratedPullbackIterates
public import Thurston.Levy.StableCompactOnMarkedRay

@[expose] public section

/-! # Stable compact-part mass from the actual calibrated pullback iterates -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S} {g : ℕ}

/-- The actual rescaled pullback measures give positive projected
mass on a stable compact part of the cylinder-free ray. -/
theorem exists_stable_compact_of_calibrated_pullback_measure
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3)) (h : PullbackHyp (A : Set S) f)
    (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S) (k : ℕ)
    (p₀ : puncturedOpens (m₀.markImage A))
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (hunit : quadDiffNorm q = 1)
    (r : ∀ t : ℝ≥0, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t : ℝ≥0, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans
      ((m t).puncturedMarking A)) q (r t) (teichRayParameter t))
    (hDist : ∀ s t, 0 ≤ s → s ≤ t →
      MarkedStructure.teichDist (A : Set S) (h.pb^[k] (m s)) (h.pb^[k] (m t)) ≤ t - s)
    (G : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hNorm : ∀ t, 0 ≤ t → normSq (h.pb^[k] (m t)) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hPositive : 0 < normSq (h.pb^[k] (m 0)) G)
    (η : ∀ t : ℝ≥0, AnnularFoliationRealisation G (h.pb^[k] (m t)))
    {K₀ : ℝ} (hK : 1 < K₀) {d : ℕ} (hPack : CurveClassPackingBound A d)
    (hAngle : ∀ t : ℝ≥0, ∀ v : ℂ, ‖v‖ = 1 →
      FlatDiscAngleFormula (v • ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t)))
    (hBands : ∀ t : ℝ≥0, HasConformalBandsBetweenFlatCores ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t))
    [MeasurableSpace (puncturedOpens A)] [BorelSpace (puncturedOpens A)]
    [MeasurableSpace (puncturedOpens (m₀.markImage A))]
    [BorelSpace (puncturedOpens (m₀.markImage A))]
    [MeasurableSpace (puncturedOpens ((h.pb^[k] m₀).markImage A))]
    [BorelSpace (puncturedOpens ((h.pb^[k] m₀).markImage A))]
    [∀ t : ℝ≥0, MeasurableSpace (puncturedOpens ((m t).markImage A))]
    [∀ t : ℝ≥0, BorelSpace (puncturedOpens ((m t).markImage A))]
    [∀ t : ℝ≥0, MeasurableSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A))]
    [∀ t : ℝ≥0, BorelSpace (puncturedOpens ((h.pb^[k] (m t)).markImage A))]
    (StableCompact : (ℕ → ℝ) → (ℕ → Set (puncturedOpens (m₀.markImage A))) → Prop)
    (hStable : ∀ t K σ, StrictMono σ → StableCompact t K → StableCompact (t ∘ σ) (K ∘ σ))
    (hGeom : let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ StableCompact (t ∘ σ))) :
    let M₀ := fun j => h.pb^[j] m₀
    let V := puncturedRegularRayDomain f A M₀ k p₀ q
    let H : puncturedOpens ((M₀ k).markImage A) → puncturedOpens (m₀.markImage A) :=
      puncturedCompMap f M₀ A k p₀
    let ψ (t : ℝ) := ((M₀ k).puncturedMarking A).symm.trans ((h.pb^[k] (m t.toNNReal)).puncturedMarking A)
    letI (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((h.pb^[k] (m t)).markImage A)) :=
      ((h.pb^[k] (m t)).puncturedMarking A).symm.secondCountableTopology
    let ν (t : ℝ) := rayReferenceArea (ψ t) (η t.toNNReal).q t
    let lam (t : ℝ) := rayProjectedArea H V (ν t)
    ∃ (t : ℕ → ℝ) (K : ℕ → Set (puncturedOpens (m₀.markImage A))) (a : ℝ≥0∞),
      Tendsto t atTop atTop ∧ StableCompact t K ∧ 0 < a ∧ ∀ n, a ≤ lam (t n) (K n) := by
  intro M₀ V H ψ ν lam
  letI (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((h.pb^[k] (m t)).markImage A)) :=
    ((h.pb^[k] (m t)).puncturedMarking A).symm.secondCountableTopology
  letI : Nonempty (puncturedOpens (m₀.markImage A)) := ⟨p₀⟩
  letI : SecondCountableTopology (puncturedOpens (m₀.markImage A)) :=
    (m₀.puncturedMarking A).symm.secondCountableTopology
  obtain ⟨E, νLim, hE, hFinLim, -, -, -, hMass, -, hAC, hUnif⟩ :=
    exists_uniform_calibrated_pullback_measure h m₀ m k p₀ r hT hDist G hC hNorm hPositive η
  let lamLim := rayProjectedArea H V νLim
  letI : IsFiniteMeasure νLim := hFinLim
  letI : IsFiniteMeasure lamLim := (νLim.restrict V).isFiniteMeasure_map H
  letI (t : ℝ) : IsFiniteMeasure (ν t) := by
    have hζ : quadDiffNorm (η t.toNNReal).q ≠ ⊤ := by
      rw [(η t.toNNReal).norm_eq]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hNorm t.toNNReal t.toNNReal.2)
    letI : IsFiniteMeasure (quadAreaMeasure (η t.toNNReal).q) := ⟨by
      rw [quadAreaMeasure_univ (η t.toNNReal).holomorphic]
      exact hζ.lt_top⟩
    letI : IsFiniteMeasure (Measure.map (ψ t).symm (quadAreaMeasure (η t.toNNReal).q)) :=
      (quadAreaMeasure (η t.toNNReal).q).isFiniteMeasure_map (ψ t).symm
    refine ⟨?_⟩
    change (ENNReal.ofReal (Real.exp (2 * t)) • Measure.map (ψ t).symm (quadAreaMeasure (η t.toNNReal).q)) univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  letI (t : ℝ) : IsFiniteMeasure (lam t) := ((ν t).restrict V).isFiniteMeasure_map H
  exact exists_positive_stable_compact_on_marked_ray hg hex hthree m₀ (fun t => m t) hNo hunit
    r hT hK hPack hAngle hBands p₀ lam lamLim hAC hE hMass hUnif StableCompact hStable hGeom

end Thurston