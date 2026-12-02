module

public import Thurston.Cylinder.LiftQDHol
public import Thurston.Cylinder.CylinderArea

@[expose] public section

/-! # Natural maps on the regular locus, read in ambient charts (ANSWER Q0010, route (B))

* `natural_of_pref`: a unit natural-parameter identity in the preferred chart at the image point
  transfers to every chart, for a differential obeying the transformation law there.
* `natural_val_of_natAt`: a natural map `g : ℂ → V` of the holomorphic lifted differential on the
  open subsurface `V` (`liftQDHol q (G ∘ val)`), composed with the inclusion, satisfies the unit
  identity for `liftQD q G` in every chart of `Y` (the `hnat` input of
  `densityArea_flatDensity_image_le_of_family`).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Natural in the preferred chart ⇒ natural in every chart.** -/
theorem natural_of_pref {q : Y → ℂ → ℂ} {F : ℂ → Y} {u : ℂ} (hF : ContinuousAt F u)
    (hlaw : ∀ y : Y, F u ∈ (chartAt ℂ y).source →
      q (F u) (chartAt ℂ (F u) (F u)) = q y (chartTransition y (F u) (chartAt ℂ (F u) (F u))) *
        deriv (chartTransition y (F u)) (chartAt ℂ (F u) (F u)) ^ 2)
    {v : ℂ} (hv : HasDerivAt (chartComp F (F u)) v u)
    (hpref : ‖q (F u) (chartAt ℂ (F u) (F u))‖ * ‖v‖ ^ 2 = 1)
    (y : Y) (hy : F u ∈ (chartAt ℂ y).source) :
    ‖q y (chartComp F y u)‖ * ‖deriv (chartComp F y) u‖ ^ 2 = 1 := by
  set x₀ := F u with hx₀
  have hsrc : x₀ ∈ (chartAt ℂ x₀).source := mem_chart_source ℂ x₀
  set z := chartAt ℂ x₀ x₀ with hz
  have hzt : z ∈ (chartAt ℂ x₀).target := (chartAt ℂ x₀).map_source hsrc
  have hzs : (chartAt ℂ x₀).symm z = x₀ := (chartAt ℂ x₀).left_inv hsrc
  set τ := chartTransition y x₀ with hτ
  obtain ⟨hτd, -⟩ := s23_transition y x₀ hzt (by rw [hzs]; exact hy)
  have hku : chartComp F x₀ u = z := rfl
  have heq : chartComp F y =ᶠ[𝓝 u] τ ∘ chartComp F x₀ := by
    filter_upwards [hF.eventually ((chartAt ℂ x₀).open_source.mem_nhds hsrc)] with w hw
    show chartAt ℂ y (F w) = chartAt ℂ y ((chartAt ℂ x₀).symm (chartAt ℂ x₀ (F w)))
    rw [(chartAt ℂ x₀).left_inv hw]
  have hderiv : deriv (chartComp F y) u = deriv τ z * v := by
    rw [heq.deriv_eq]
    exact (HasDerivAt.comp (h₂ := τ) u (hku ▸ hτd.hasDerivAt) hv).deriv
  have hval : chartComp F y u = τ z := by
    show chartAt ℂ y (F u) = chartAt ℂ y ((chartAt ℂ x₀).symm z)
    rw [hzs]
  rw [hlaw y hy, norm_mul, norm_pow] at hpref
  rw [hval, hderiv, norm_mul, mul_pow, ← hpref]
  ring


variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- **Natural maps on the regular locus are natural in ambient charts** (ANSWER Q0010). -/
theorem natural_val_of_natAt {q : X → ℂ → ℂ} {G : Y → X} {V : TopologicalSpace.Opens Y}
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {g : ℂ → V} {u : ℂ}
    (hnat : s26v_a_IsNatAt (liftQDHol q (fun p : V => G p)) g u) (y : Y)
    (hy : (g u : Y) ∈ (chartAt ℂ y).source) :
    ‖liftQD q G y (chartComp (fun w => (g w : Y)) y u)‖ *
      ‖deriv (chartComp (fun w => (g w : Y)) y) u‖ ^ 2 = 1 := by
  obtain ⟨hc, v, hv, hqv⟩ := hnat
  set p : V := g u with hp
  have hpsrc : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  set z₀ := chartAt ℂ p p with hz₀
  have hz₀t : z₀ ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpsrc
  have hz₀' : z₀ = chartAt ℂ (p : Y) (p : Y) := rfl
  have hpY : (p : Y) ∈ (chartAt ℂ (p : Y)).source := mem_chart_source ℂ (p : Y)
  have hz₀tY : z₀ ∈ (chartAt ℂ (p : Y)).target := (chartAt ℂ (p : Y)).map_source hpY
  have hsymmY : (chartAt ℂ (p : Y)).symm z₀ = p := (chartAt ℂ (p : Y)).left_inv hpY
  have hsymmV : (chartAt ℂ p).symm z₀ = p := (chartAt ℂ p).left_inv hpsrc
  -- the lifted coefficient on `V` at `z₀` is the ambient one
  have hlift : liftQDHol q (fun w : V => G w) p z₀ = liftQD q G (p : Y) z₀ := by
    rw [liftQDHol_eq hz₀t]
    unfold liftQD
    rw [hsymmV, hsymmY]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq V (x := p)]
      with z' hz'
    simp only [Function.comp_apply] at hz'
    rw [hz']
  refine natural_of_pref (F := fun w => (g w : Y)) (continuous_subtype_val.continuousAt.comp hc)
    (fun y' hy' => ?_) (v := v) hv ?_ y hy
  · have hzy : (chartAt ℂ (p : Y)).symm z₀ ∈ (chartAt ℂ y').source := by rw [hsymmY]; exact hy'
    have hGp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ (p : Y)).symm z₀) := by
      rw [hsymmY]; exact hG _ p.2
    exact liftQD_law hz₀tY hzy hGp
  · show ‖liftQD q G (p : Y) z₀‖ * ‖v‖ ^ 2 = 1
    rw [← hlift, ← norm_pow, ← norm_mul, hqv, norm_one]
end Thurston
