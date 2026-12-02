module

public import Thurston.Analysis.MatchedAngularIntegral
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # Measurable representatives of the actual angular integrands -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- A coefficient of the actual lifted direction is measurable on the
chart part of an open holomorphy domain. -/
theorem measurable_indicator_liftQD_open {q : Z → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → Z} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G v) (y : Y) :
    let T := (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' V
    IsOpen T ∧ Measurable (T.indicator (liftQD q G y)) := by
  classical
  intro T
  have hT : IsOpen T := (chartAt ℂ y).isOpen_inter_preimage_symm hV
  refine ⟨hT, ?_⟩
  rw [← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hT.measurableSet
  intro z hz
  have he : ∀ᶠ w in 𝓝 z, w ∈ T := hT.mem_nhds hz
  exact (continuousAt_liftQD hq hz.1 (he.mono fun w hw => hG _ hw.2)).continuousWithinAt

/-- The actual angular and exterior expression has a measurable representative
agreeing pointwise throughout the natural domain of the paired charts. -/
theorem exists_measurable_lifted_angularMass {q : Z → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → Z} {V : Set Y} (hV : IsOpen V)
    (hG : ∀ v ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G v)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h) (x : X) (y : Y) :
    let g := MS.pairExpr h x y
    let T := (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' V
    let U := MS.pairDomain h x y ∩ g ⁻¹' T
    IsOpen U ∧ ∃ D : ℂ → ℝ, Measurable D ∧ ∀ z ∈ MS.pairDomain h x y,
      D z = U.indicator (fun w => jacobian g w *
        (‖r y (g w)‖ - quadraticProjection (liftQD q G y (g w)) (r y (g w)))) z +
        Uᶜ.indicator (fun w => (transportedQuadraticArea r h x y w).toReal) z := by
  classical
  intro g T U
  let W := MS.pairDomain h x y
  let b := W.piecewise g (fun _ => 0)
  have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 x y
  have hb : Measurable b := hqc.2.2.1.1.measurable_piecewise continuousOn_const hqc.1.measurableSet
  obtain ⟨hT, hTm⟩ := measurable_indicator_liftQD_open hq hV hG y
  have hU : IsOpen U := hqc.2.2.1.1.isOpen_inter_preimage hqc.1 hT
  let R := r y ∘ b
  let Q := T.indicator (liftQD q G y) ∘ b
  have hR : Measurable R := (measurable_coeff_of_isHolQuadDiff hr y).comp hb
  have hQ : Measurable Q := hTm.comp hb
  have hJ : Measurable (jacobian g) :=
    ((measurable_dz g).norm.pow_const 2).sub ((measurable_dzbar g).norm.pow_const 2)
  have hP : Measurable (fun z => quadraticProjection (Q z) (R z)) := by
    unfold quadraticProjection
    exact Complex.continuous_re.measurable.comp
      ((((continuous_star.measurable.comp hQ).div
        (Complex.continuous_ofReal.measurable.comp hQ.norm))).mul hR)
  let D := U.indicator (fun z => jacobian g z * (‖R z‖ - quadraticProjection (Q z) (R z))) +
    Uᶜ.indicator (fun z => (transportedQuadraticArea r h x y z).toReal)
  have hD : Measurable D := ((hJ.mul (hR.norm.sub hP)).indicator hU.measurableSet).add
    ((ENNReal.measurable_toReal.comp (measurable_transportedQuadraticArea hr hh x y)).indicator
      hU.measurableSet.compl)
  refine ⟨hU, D, hD, fun z hz => ?_⟩
  dsimp only [D, Pi.add_apply]
  congr 1
  by_cases hu : z ∈ U
  · have hbz : b z = g z := piecewise_eq_of_mem _ _ _ hz
    have hgz : g z ∈ T := hu.2
    rw [indicator_of_mem hu, indicator_of_mem hu]
    dsimp only [R, Q, Function.comp_apply]
    rw [hbz, indicator_of_mem hgz]
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

end Thurston
