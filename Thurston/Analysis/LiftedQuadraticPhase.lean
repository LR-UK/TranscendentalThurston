module

public import Thurston.Analysis.BranchProjectionIntegrals
public import Thurston.Analysis.AngularEnergy
public import Thurston.Cylinder.CaseERay

@[expose] public section

/-! # The normalised signed projection as an intrinsic function of the source point -/

open Set Filter Topology Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The cosine expressed by a pair of quadratic coefficients is unchanged by
a common nonzero complex factor. Its totalised value is zero for either
vanishing coefficient. -/
def quadraticPhase (Q R : ℂ) : ℝ :=
  quadraticProjection Q R / ‖R‖

theorem quadraticPhase_mul (Q R c : ℂ) (hc : c ≠ 0) :
    quadraticPhase (Q * c) (R * c) = quadraticPhase Q R := by
  rw [quadraticPhase, quadraticPhase, quadraticProjection_mul, norm_mul, mul_comm ‖c‖]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.2 hc)

theorem abs_quadraticPhase_le_one (Q R : ℂ) : |quadraticPhase Q R| ≤ 1 := by
  by_cases hR : R = 0
  · simp [hR, quadraticPhase]
  · rw [quadraticPhase, abs_div, abs_of_nonneg (norm_nonneg _), div_le_iff₀ (norm_pos_iff.2 hR), one_mul]
    exact abs_quadraticProjection_le_norm _ _

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The signed phase of the source differential relative to the pulled-back
direction on the regular domain, extended by zero on the exterior. -/
def liftedQuadraticPhase (q : X → ℂ → ℂ) (r : Y → ℂ → ℂ) (G : Y → X) (V : Set Y) : Y → ℝ :=
  V.indicator fun y => quadraticPhase
    (liftQD q G y (chartAt ℂ y y)) (r y (chartAt ℂ y y))

/-- Either preferred chart of a common point gives the same local phase. -/
theorem quadraticPhase_liftQD_chart {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) {G : Y → X} (a : Y) {y : Y} (hy : y ∈ (chartAt ℂ a).source)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    quadraticPhase (liftQD q G a (chartAt ℂ a y)) (r a (chartAt ℂ a y)) =
      quadraticPhase (liftQD q G y (chartAt ℂ y y)) (r y (chartAt ℂ y y)) := by
  have hz := (chartAt ℂ a).map_source hy
  have he := (chartAt ℂ a).left_inv hy
  have hs : (chartAt ℂ a).symm (chartAt ℂ a y) ∈ (chartAt ℂ y).source := by
    rw [he]
    exact mem_chart_source ℂ y
  have hQ := liftQD_law (q := q) hz hs (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G
    ((chartAt ℂ a).symm (chartAt ℂ a y)) by rwa [he])
  have hR := hr.1.2 y a _ hz hs
  have hd := (s23_transition y a hz hs).2
  have ht : chartTransition y a (chartAt ℂ a y) = chartAt ℂ y y := by
    change chartAt ℂ y ((chartAt ℂ a).symm (chartAt ℂ a y)) = _
    rw [he]
  rw [ht] at hQ
  simp only [ht, zpow_ofNat, pow_zero, mul_one] at hR
  rw [hQ, hR, quadraticPhase_mul _ _ _ (pow_ne_zero _ hd)]

theorem liftedQuadraticPhase_in_chart {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) {G : Y → X} {V : Set Y} (a : Y) {y : Y}
    (hyV : y ∈ V) (hy : y ∈ (chartAt ℂ a).source)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    liftedQuadraticPhase q r G V y =
      quadraticPhase (liftQD q G a (chartAt ℂ a y)) (r a (chartAt ℂ a y)) := by
  rw [liftedQuadraticPhase, indicator_of_mem hyV]
  exact (quadraticPhase_liftQD_chart hr a hy hG).symm

set_option maxHeartbeats 600000 in
/-- The lifted phase is measurable. On the open part where both coefficients
are nonzero it is continuous locally in a preferred chart. -/
theorem measurable_liftedQuadraticPhase [MeasurableSpace Y] [BorelSpace Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hnz : ∀ y ∈ V, liftQD q G y (chartAt ℂ y y) ≠ 0) :
    Measurable (liftedQuadraticPhase q r G V) := by
  classical
  let U := V ∩ {y | IsRegularPoint r y}
  have hU : IsOpen U := hV.inter (isOpen_regularPoint hr)
  let P (y : Y) := quadraticPhase (liftQD q G y (chartAt ℂ y y)) (r y (chartAt ℂ y y))
  have heq : liftedQuadraticPhase q r G V = U.piecewise P (fun _ => 0) := by
    funext y
    by_cases h₁ : y ∈ V
    · rw [liftedQuadraticPhase, indicator_of_mem h₁]
      by_cases h₂ : IsRegularPoint r y
      · change P y = U.piecewise P (fun _ => 0) y
        rw [piecewise_eq_of_mem _ _ _ (show y ∈ U from ⟨h₁, h₂⟩)]
      · have h₀ : r y (chartAt ℂ y y) = 0 := not_ne_iff.1 h₂
        rw [piecewise_eq_of_notMem _ _ _ (show y ∉ U from fun h => h₂ h.2)]
        simp [quadraticPhase, h₀]
    · rw [liftedQuadraticPhase, indicator_of_notMem h₁,
        piecewise_eq_of_notMem _ _ _ (show y ∉ U from fun h => h₁ h.1)]
  rw [heq]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
  intro y hy
  have hy' : y ∈ V ∧ IsRegularPoint r y := hy
  let e := chartAt ℂ y
  let a := e y
  have hs : y ∈ e.source := mem_chart_source ℂ y
  have ha : a ∈ e.target := e.map_source hs
  have hleft : e.symm a = y := e.left_inv hs
  have he : ContinuousAt e y := e.continuousAt hs
  let Q := liftQD q G y
  let R := r y
  have hQ : ContinuousAt Q a := continuousAt_liftQD hq ha (by
    have hcont := e.continuousAt_symm ha
    have hm : ∀ᶠ z in 𝓝 a, e.symm z ∈ V := hcont.eventually
      (hV.mem_nhds (hleft.symm ▸ hy'.1))
    exact hm.mono fun z hz => hG _ hz)
  have hR : ContinuousAt R a := (hr.2 y).continuousOn.continuousAt (e.open_target.mem_nhds ha)
  have hQne : Q a ≠ 0 := hnz y hy'.1
  have hRne : R a ≠ 0 := hy'.2
  have hQn : (‖Q a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hQne
  have hf : ContinuousAt (fun z => quadraticPhase (Q z) (R z)) a := by
    unfold quadraticPhase quadraticProjection
    exact (Complex.continuous_re.continuousAt.comp
      (((continuous_star.continuousAt.comp hQ).div
        (Complex.continuous_ofReal.continuousAt.comp hQ.norm) hQn).mul hR)).div hR.norm
      (norm_ne_zero_iff.2 hRne)
  have hfc : ContinuousAt (fun z => quadraticPhase (Q (e z)) (R (e z))) y := hf.comp he
  refine hfc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((hV.inter e.open_source).mem_nhds ⟨hy'.1, hs⟩)] with z hz
    change quadraticPhase (liftQD q G z (chartAt ℂ z z)) (r z (chartAt ℂ z z)) =
      quadraticPhase (liftQD q G y (chartAt ℂ y z)) (r y (chartAt ℂ y z))
    exact (quadraticPhase_liftQD_chart hr y hz.2 (hG z hz.1)).symm
  · rfl

end Thurston
