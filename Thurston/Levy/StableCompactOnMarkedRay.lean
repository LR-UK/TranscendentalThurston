module

public import Thurston.Levy.ActualRayCylinderFamily
public import Thurston.Levy.StableRayPositiveCore
public import Thurston.Analysis.NormalisedTeichFlatArea

@[expose] public section

/-! # Stable compact-part concentration on the exact marked ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- Positive projected mass on the exact marked ray concentrates on a
stable compact part. The finite long-cylinder family and normalized
area transport are derived on the actual moving surfaces. -/
theorem exists_positive_stable_compact_on_marked_ray
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    (m₀ : MarkedStructure S) (m : ℝ≥0 → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (hunit : quadDiffNorm q = 1)
    (r : ∀ t, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A))
      q (r t) (teichRayParameter t))
    {K₀ : ℝ} (hK₀ : 1 < K₀) {d : ℕ} (hPack : CurveClassPackingBound A d)
    (hAngle : ∀ t : ℝ≥0, ∀ v : ℂ, ‖v‖ = 1 →
      FlatDiscAngleFormula (v • ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t)))
    (hBands : ∀ t : ℝ≥0, HasConformalBandsBetweenFlatCores ((Real.exp (-(2 * (t : ℝ))) : ℂ) • r t))
    (p₀ : puncturedOpens (m₀.markImage A))
    [SecondCountableTopology (puncturedOpens (m₀.markImage A))]
    [MeasurableSpace (puncturedOpens (m₀.markImage A))]
    [BorelSpace (puncturedOpens (m₀.markImage A))]
    [∀ t, MeasurableSpace (puncturedOpens ((m t).markImage A))]
    [∀ t, BorelSpace (puncturedOpens ((m t).markImage A))]
    (lam : ℝ → Measure (puncturedOpens (m₀.markImage A))) [∀ t, IsFiniteMeasure (lam t)]
    (lamLim : Measure (puncturedOpens (m₀.markImage A))) [IsFiniteMeasure lamLim]
    (hac : ∀ t, lam t ≪ quadAreaMeasure q)
    {E : ℝ} (hE : 0 < E) (hLim : lamLim univ = ENNReal.ofReal E)
    (hUnif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ B, MeasurableSet B →
      lamLim B ≤ lam s B + ε ∧ lam s B ≤ lamLim B + ε)
    (StableCompact : (ℕ → ℝ) → (ℕ → Set (puncturedOpens (m₀.markImage A))) → Prop)
    (hStable : ∀ t K σ, StrictMono σ → StableCompact t K → StableCompact (t ∘ σ) (K ∘ σ))
    (hGeom : let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ StableCompact (t ∘ σ))) :
    ∃ (t : ℕ → ℝ) (K : ℕ → Set (puncturedOpens (m₀.markImage A))) (a : ℝ≥0∞),
      Tendsto t atTop atTop ∧ StableCompact t K ∧ 0 < a ∧ ∀ n, a ≤ lam (t n) (K n) := by
  let X := puncturedOpens (m₀.markImage A)
  let Y (t : ℝ) := puncturedOpens ((m t.toNNReal).markImage A)
  let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
  let b (t : ℝ≥0) : ℂ := Real.exp (-(2 * (t : ℝ)))
  let Q (t : ℝ) : Y t → ℂ → ℂ := b t.toNNReal • r t.toNNReal
  letI : Nonempty X := ⟨p₀⟩
  letI (t : ℝ) : T2Space (Y t) := (φ t).t2Space
  letI (t : ℝ) : Nonempty (Y t) := ⟨φ t p₀⟩
  letI (t : ℝ) : SecondCountableTopology (Y t) := (φ t).symm.secondCountableTopology
  letI (t : ℝ) : MeasurableSpace (Y t) := inferInstanceAs (MeasurableSpace (puncturedOpens ((m t.toNNReal).markImage A)))
  letI (t : ℝ) : BorelSpace (Y t) := inferInstanceAs (BorelSpace (puncturedOpens ((m t.toNNReal).markImage A)))
  have hQ (t : ℝ) : IsHolQuadDiff (Q t) := (holQuadDiffSubmodule _).smul_mem _ (hT t.toNNReal).terminal
  have hN (t : ℝ) : quadDiffNorm (Q t) ≤ 1 := by
    change quadDiffNorm (b t.toNNReal • r t.toNNReal) ≤ 1
    rw [quadDiffNorm_normalised_teichmuller (hT t.toNNReal) (stretch_teichRayParameter t.toNNReal.2), hunit]
  have hArea (t : ℝ) : Measure.map (φ t).symm (quadAreaMeasure (Q t)) = quadAreaMeasure q :=
    map_quadAreaMeasure_symm_normalised_teichmuller (hT t.toNNReal) (stretch_teichRayParameter t.toNNReal.2)
  letI : IsFiniteMeasure (quadAreaMeasure q) := ⟨by
    rw [quadAreaMeasure_univ (hT 0).initial, hunit]
    exact ENNReal.one_lt_top⟩
  have hb (t : ℝ≥0) : b t ≠ 0 := by
    dsimp [b]
    exact_mod_cast Real.exp_ne_zero _
  obtain ⟨cyl, hC, hM, hU, hExit⟩ :=
    exists_actual_long_cylinder_family hg hex hthree m₀ m hNo r hT b hb hK₀ hPack hAngle hBands
  have hU' : ∀ᶠ t in atTop, (⋃ C ∈ cyl t, C) =
      (φ t).symm '' longMaximalFlatCylinderRegion (Q t) (ENNReal.ofReal K₀) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he := hU t.toNNReal
    rw [Real.coe_toNNReal t ht] at he
    exact he
  exact exists_positive_stable_core_of_ray_area φ Q hQ hN (quadAreaMeasure q) hArea
    lam lamLim hac hE hLim hUnif (zero_lt_one.trans hK₀) (Nat.succ_pos d) cyl
    (fun t => (hC t).trans (Nat.le_succ d)) hM hU' hExit StableCompact hStable hGeom

end Thurston