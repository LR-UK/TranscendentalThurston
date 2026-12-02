module

public import Thurston.Levy.CalibratedStableCompact
public import Thurston.Levy.RetainedStableRayChart
public import Thurston.Analysis.MarkedReferenceScalar
public import Thurston.Analysis.ScaledInverseSheetAngularDefect
public import Thurston.Analysis.NormalisedTeichFlatArea
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

/-! # The calibrated cylinder-free ray produces a retained actual sheet -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped ContDiff Manifold ENNReal NNReal
noncomputable section
namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S} {g : ℕ}

set_option maxHeartbeats 2000000 in
/-- The cylinder-free ray has a stable component with a retained
actual inverse sheet. The same calibrated differential has vanishing
total angular defect at the retained times. -/
theorem exists_retained_stable_ray_chart_of_calibration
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
    (hGeom : let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ (StableMarkedCompactParts.{u} φ) (t ∘ σ))) :
    let M₀ := fun j => h.pb^[j] m₀
    let M (t : ℝ) (j : ℕ) := h.pb^[j] (m t.toNNReal)
    let φ (t : ℝ) := (m₀.puncturedMarking A).symm.trans ((m t.toNNReal).puncturedMarking A)
    let ψ (t : ℝ) := ((M₀ k).puncturedMarking A).symm.trans ((M t k).puncturedMarking A)
    let p (t : ℝ) := φ t p₀
    let Q (t : ℝ) := (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) • r t.toNNReal
    let ζ (t : ℝ) := (Real.exp (2 * t) : ℂ) • (η t.toNNReal).q
    letI (t : ℝ) : MeasurableSpace (puncturedOpens ((M t 0).markImage A)) :=
      inferInstanceAs (MeasurableSpace (puncturedOpens ((m t.toNNReal).markImage A)))
    letI (t : ℝ) : BorelSpace (puncturedOpens ((M t 0).markImage A)) :=
      inferInstanceAs (BorelSpace (puncturedOpens ((m t.toNNReal).markImage A)))
    letI (t : ℝ) : MeasurableSpace (puncturedOpens ((M t k).markImage A)) :=
      inferInstanceAs (MeasurableSpace (puncturedOpens ((h.pb^[k] (m t.toNNReal)).markImage A)))
    letI (t : ℝ) : BorelSpace (puncturedOpens ((M t k).markImage A)) :=
      inferInstanceAs (BorelSpace (puncturedOpens ((h.pb^[k] (m t.toNNReal)).markImage A)))
    letI (t : ℝ) : SecondCountableTopology (puncturedOpens ((M t 0).markImage A)) :=
      ((m t.toNNReal).puncturedMarking A).symm.secondCountableTopology
    letI (t : ℝ) : SecondCountableTopology (puncturedOpens ((M t k).markImage A)) :=
      ((M t k).puncturedMarking A).symm.secondCountableTopology
    letI (t : ℝ) : Nonempty (puncturedOpens ((M t k).markImage A)) :=
      ⟨((m₀.puncturedMarking A).symm.trans ((M t k).puncturedMarking A)) p₀⟩
    letI (t : ℝ) : Nonempty (puncturedOpens ((M t 0).markImage A)) := ⟨p t⟩
    let P (t : ℝ) := puncturedCompMap f (M t) A k (p t)
    let V (t : ℝ) := puncturedRegularRayDomain f A (M t) k (p t) (Q t)
    ∃ R : RetainedStableRayChart.{u, u, u}
        (fun t => puncturedCompositeDomain f (M t) A k) P
        (fun t => quadAreaMeasure (Q t)) (fun t => quadAreaMeasure (ζ t)),
      (∀ n, quadDiffNorm (ζ (R.time n)) ≤ C) ∧
      (∀ n, quadDiffNorm (Q (R.time n)) = 1) ∧
      Tendsto (fun n : ℕ => (quadDiffNorm (ζ (R.time n))).toReal -
        ∫ z in V (R.time n), liftedQuadraticPhase (Q (R.time n)) (ζ (R.time n))
          (P (R.time n)) (V (R.time n)) z ∂quadAreaMeasure (ζ (R.time n))) atTop (𝓝 0) := by
  intro M₀ M φ ψ p Q ζ P V
  let (t : ℝ) : MeasurableSpace (puncturedOpens ((M t 0).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((m t.toNNReal).markImage A)))
  let (t : ℝ) : BorelSpace (puncturedOpens ((M t 0).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((m t.toNNReal).markImage A)))
  let (t : ℝ) : MeasurableSpace (puncturedOpens ((M t k).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens ((h.pb^[k] (m t.toNNReal)).markImage A)))
  let (t : ℝ) : BorelSpace (puncturedOpens ((M t k).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens ((h.pb^[k] (m t.toNNReal)).markImage A)))
  let (t : ℝ) : SecondCountableTopology (puncturedOpens ((M t 0).markImage A)) :=
    ((m t.toNNReal).puncturedMarking A).symm.secondCountableTopology
  let (t : ℝ) : SecondCountableTopology (puncturedOpens ((M t k).markImage A)) :=
    ((M t k).puncturedMarking A).symm.secondCountableTopology
  let (t : ℝ) : Nonempty (puncturedOpens ((M t k).markImage A)) :=
    ⟨((m₀.puncturedMarking A).symm.trans ((M t k).puncturedMarking A)) p₀⟩
  let (t : ℝ) : Nonempty (puncturedOpens ((M t 0).markImage A)) := ⟨p t⟩
  let : MeasurableSpace (puncturedOpens ((M₀ 0).markImage A)) :=
    inferInstanceAs (MeasurableSpace (puncturedOpens (m₀.markImage A)))
  let : BorelSpace (puncturedOpens ((M₀ 0).markImage A)) :=
    inferInstanceAs (BorelSpace (puncturedOpens (m₀.markImage A)))
  let (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((m t).markImage A)) :=
    ((m t).puncturedMarking A).symm.secondCountableTopology
  let (t : ℝ≥0) : Nonempty (puncturedOpens ((m t).markImage A)) :=
    ⟨((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)) p₀⟩
  let V₀ := puncturedRegularRayDomain f A M₀ k p₀ q
  let H := puncturedCompMap f M₀ A k p₀
  let ν (t : ℝ) := rayReferenceArea (ψ t) (η t.toNNReal).q t
  let lam (t : ℝ) := rayProjectedArea H V₀ (ν t)
  let δ (t : ℝ) := (quadDiffNorm (ζ t)).toReal -
    ∫ z in V t, liftedQuadraticPhase (Q t) (ζ t) (P t) (V t) z ∂quadAreaMeasure (ζ t)
  let : Nonempty (puncturedOpens (m₀.markImage A)) := ⟨p₀⟩
  let : SecondCountableTopology (puncturedOpens (m₀.markImage A)) :=
    (m₀.puncturedMarking A).symm.secondCountableTopology
  let : SecondCountableTopology (puncturedOpens ((M₀ 0).markImage A)) :=
    ((M₀ 0).puncturedMarking A).symm.secondCountableTopology
  let hSCref : SecondCountableTopology (puncturedOpens ((M₀ k).markImage A)) :=
    ((M₀ k).puncturedMarking A).symm.secondCountableTopology
  let := hSCref
  let (t : ℝ) : T2Space (m t.toNNReal).carrier := (m t.toNNReal).marking.t2Space
  have hMark : IsHolQuadDiff q := (hT 0).initial
  have hHol (t : ℝ) : IsHolQuadDiff (ζ t) :=
    (holQuadDiffSubmodule _).smul_mem _ (η t.toNNReal).holomorphic
  have hZeta0 (t : ℝ) : quadDiffNorm (η t.toNNReal).q ≠ ⊤ := by
    rw [(η t.toNNReal).norm_eq]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hNorm _ t.toNNReal.2)
  have hFin (t : ℝ) : quadDiffNorm (ζ t) ≠ ⊤ := by
    change quadDiffNorm ((Real.exp (2 * t) : ℂ) • (η t.toNNReal).q) ≠ ⊤
    rw [s82cmp_quadDiffNorm_smul _ (Real.exp_pos _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hZeta0 t)
  have hZeta (t : ℝ) (ht : 0 ≤ t) : quadDiffNorm (ζ t) ≤ C := by
    change quadDiffNorm ((Real.exp (2 * t) : ℂ) • (η t.toNNReal).q) ≤ C
    rw [s82cmp_quadDiffNorm_smul _ (Real.exp_pos _), (η t.toNNReal).norm_eq]
    have h : ENNReal.ofReal (Real.exp (2 * t)) * normSq (M t k) G ≤
        ENNReal.ofReal (Real.exp (2 * t)) *
          (C * ENNReal.ofReal (Real.exp (-(2 * (t.toNNReal : ℝ))))) := by
      gcongr
      exact hNorm _ t.toNNReal.2
    rw [Real.coe_toNNReal _ ht, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h
    exact h
  have hQ (t : ℝ) : quadDiffNorm (Q t) = 1 :=
    (quadDiffNorm_normalised_teichmuller (hT t.toNNReal) (stretch_teichRayParameter t.toNNReal.2)).trans hunit
  have hArea (t : ℝ) : Measure.map (φ t).symm (quadAreaMeasure (Q t)) = quadAreaMeasure q :=
    map_quadAreaMeasure_symm_normalised_teichmuller (hT t.toNNReal) (stretch_teichRayParameter t.toNNReal.2)
  obtain ⟨E₀, νLim, -, hνFin, hExt, hUnif, hDef, -, hAC, -, hUnifP⟩ :=
    exists_uniform_calibrated_pullback_measure h m₀ m k p₀ r hT hDist G hC hNorm hPositive η
  let : IsFiniteMeasure νLim := hνFin
  have hV (t : ℝ) : V t = ψ t '' V₀ := by
    have hQne : (Real.exp (-(2 * (t.toNNReal : ℝ))) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
    have hSame (z : puncturedOpens ((M t k).markImage A)) :
        z ∈ V t ↔ z ∈ puncturedRegularRayDomain f A (M t) k (p t) (r t.toNNReal) := by
      change (_ ∧ LiZhongQC.IsRegularPoint (Q t) _) ↔ _
      exact and_congr_right fun _ => (s26_isRegularPoint_smul hQne _)
    ext z
    constructor
    · intro hz
      let v := (ψ t).symm z
      refine ⟨v, ?_, (ψ t).apply_symm_apply z⟩
      apply (punctured_regular_ray_mem_iff (f := f) (M := M₀) (N := M t) (k := k) p₀ (p t) (hT t.toNNReal) v).1
      change ψ t v ∈ puncturedRegularRayDomain f A (M t) k (p t) (r t.toNNReal)
      rw [(ψ t).apply_symm_apply]
      exact (hSame z).1 hz
    · rintro ⟨v, hv, rfl⟩
      exact (hSame _).2 ((punctured_regular_ray_mem_iff (f := f) (M := M₀) (N := M t) (k := k) p₀ (p t) (hT t.toNNReal) v).2 hv)
  have hZero : Tendsto δ atTop (𝓝 0) := by
    apply hDef.congr'
    apply Eventually.of_forall
    intro t
    change _ = ((quadDiffNorm (ζ t)).toReal -
      ∫ z in V t, liftedQuadraticPhase (Q t) (ζ t) (P t) (V t) z ∂quadAreaMeasure (ζ t))
    rw [hV t, scaled_integral_angular_defect_eq (Q t) (η t.toNNReal).holomorphic (P t) _ (Real.exp_pos _)]
  obtain ⟨t, K, a, ht, hStable, ha, hMass⟩ :=
    exists_stable_compact_of_calibrated_pullback_measure hg hex hthree h m₀ m k p₀ hNo hunit
      r hT hDist G hC hNorm hPositive η hK hPack hAngle hBands
      (StableMarkedCompactParts.{u} φ) (fun _ _ _ hσ hs => hs.alongSubsequence _ hσ) hGeom
  obtain ⟨Scomp⟩ := hStable
  let : T2Space (M₀ k).carrier := (M₀ k).marking.t2Space
  let : LocallyCompactSpace (puncturedOpens ((M₀ k).markImage A)) := ChartedSpace.locallyCompactSpace ℂ _
  let : νLim.InnerRegularCompactLTTop := inferInstance
  have hFinQ : IsFiniteMeasure (quadAreaMeasure q) := ⟨by rw [quadAreaMeasure_univ hMark, hunit]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure (quadAreaMeasure q) := hFinQ
  obtain ⟨j, x, σ, hσ, hIn, ε, a₀, hEnds, hε, ha₀, hChart, hArea', hInv⟩ :=
    @exists_actual_retained_sheet_on_positive_stable_compact S _ _ _ _ _ _ _ f A h.continuous h.singularValues h.forward M₀ k
      (isPullbackChain_iterate_pb h m₀ k) (fun n => M (t n)) (fun n => isPullbackChain_iterate_pb h (m (t n).toNNReal) k)
      p₀ (fun n => p (t n)) q hMark hSCref _ _ _ _
      (fun n => ((M (t n) k).puncturedMarking A).symm.secondCountableTopology)
      (fun n => ⟨((m₀.puncturedMarking A).symm.trans ((M (t n) k).puncturedMarking A)) p₀⟩)
      _ _ (fun n => ((M (t n) 0).puncturedMarking A).symm.secondCountableTopology) _ _
      (fun n => ζ (t n)) (fun n => hHol (t n)) (fun n => hFin (t n))
      ν νLim hνFin inferInstance t ht (quadAreaMeasure q) (IsFiniteMeasure.toSigmaFinite (quadAreaMeasure q))
      (fun n => quadAreaMeasure (Q (t n))) K a
      (fun n => rayReferenceArea_eq_map_rescaled_quadDiff (ψ (t n)) (η (t n).toNNReal).holomorphic (t n))
      hExt hAC (fun e he => (hUnif e he).imp fun _ ht s hs B hB => (ht s hs B hB).1)
      (fun e he => (hUnifP e he).imp fun _ ht s hs B hB => (ht s hs B hB).2)
      (fun n => hArea (t n)) (Eventually.of_forall hMass) ha Scomp
  let time₀ := t ∘ σ
  have ht₀ : Tendsto time₀ atTop atTop := ht.comp hσ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hArea'.and hInv).and (ht₀.eventually_ge_atTop 0))
  let τ (n : ℕ) := N + n
  have hτ : StrictMono τ := fun a b hab => Nat.add_lt_add_left hab _
  have hData (n : ℕ) := hN (τ n) (Nat.le_add_right _ _)
  choose b hb using fun n => (hData n).1.2
  let := Scomp.topo j
  let := Scomp.charts j
  let := Scomp.complex j
  let base := ((Scomp.places j).alongSubsequence σ hσ).rebase hIn
  let Plac := base.alongSubsequence τ hτ
  let R : RetainedStableRayChart.{u, u, u}
      (fun t => puncturedCompositeDomain f (M t) A k) P
      (fun t => quadAreaMeasure (Q t)) (fun t => quadAreaMeasure (ζ t)) :=
    { time := time₀ ∘ τ
      time_nonneg := fun n => (hData n).2
      time_tendsto := ht₀.comp hτ.tendsto_atTop
      B := Scomp.B j
      topo := Scomp.topo j
      charts := Scomp.charts j
      complex := Scomp.complex j
      hausdorff := Scomp.hausdorff j
      connected := Scomp.connected j
      secondCountable := Scomp.secondCountable j
      b := x
      placements := Plac
      ends := Scomp.ends j
      collarGeometry := hEnds.alongSubsequence τ hτ
      β := b
      baseMass := a₀
      baseMass_pos := ha₀
      sheetMass := ε
      sheetMass_pos := hε
      baseChart := fun n => hChart (τ n)
      sheetChart := hb
      baseArea_lower := fun n => (hData n).1.1 }
  exact ⟨R, fun n => hZeta _ (R.time_nonneg n), fun n => hQ _, hZero.comp R.time_tendsto⟩

end Thurston

