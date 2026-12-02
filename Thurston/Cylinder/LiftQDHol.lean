module

public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # The lifted differential is a holomorphic quadratic differential (ANSWER Q0010)

Restricted to chart targets, the lifted differential `liftQD q G` of a holomorphic quadratic
differential `q` along an everywhere holomorphic map `G` is a holomorphic quadratic differential
(Li–Zhong `IsHolQuadDiff`). Applied on the regular locus `V` (an open Riemann surface, with
`G = compMap ∘ val`), this lets the transversal and flow constructions run on `V` (route (B)).

* `liftQDHol`, `liftQDHol_eq`, `isHolQuadDiff_liftQDHol`.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The lifted differential restricted to the chart targets. -/
def liftQDHol (q : X → ℂ → ℂ) (G : Y → X) (y : Y) : ℂ → ℂ :=
  (chartAt ℂ y).target.indicator (liftQD q G y)

omit [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω X] in
theorem liftQDHol_eq {q : X → ℂ → ℂ} {G : Y → X} {y : Y} {z : ℂ} (hz : z ∈ (chartAt ℂ y).target) :
    liftQDHol q G y z = liftQD q G y z :=
  indicator_of_mem hz _

/-- **The lifted differential is holomorphic** along an everywhere holomorphic map. -/
theorem isHolQuadDiff_liftQDHol {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    (hG : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) : IsHolQuadDiff (liftQDHol q G) := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  refine ⟨⟨fun x z hz => indicator_of_notMem hz _, fun x y z hz hzx => ?_⟩, fun x => ?_⟩
  · have hτ : chartTransition x y z ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hzx
    rw [liftQDHol_eq hz, liftQDHol_eq hτ, liftQD_law hz hzx (hG _)]
    simp
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    set y₀ := G ((chartAt ℂ x).symm z) with hy₀
    have hGc : ContinuousAt (fun z' => G ((chartAt ℂ x).symm z')) z :=
      (hG _).continuousAt.comp ((chartAt ℂ x).continuousAt_symm hz)
    have hsrc : ∀ᶠ z' in 𝓝 z, G ((chartAt ℂ x).symm z') ∈ (chartAt ℂ y₀).source :=
      hGc.eventually ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
    have htgt : ∀ᶠ z' in 𝓝 z, z' ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).open_target.mem_nhds hz
    set k : ℂ → ℂ := fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z')) with hk
    have hkd : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ k z' := by
      filter_upwards [hsrc, htgt] with z' h2 h3
      exact mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y₀) h2).comp z'
          ((hG _).comp z' (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) h3)))
    have hka : AnalyticAt ℂ k z := Complex.analyticAt_iff_eventually_differentiableAt.2 hkd
    have hkt : k z ∈ (chartAt ℂ y₀).target :=
      (chartAt ℂ y₀).map_source (mem_chart_source ℂ y₀)
    have hd : DifferentiableAt ℂ (fun z' => q y₀ (k z') * deriv k z' ^ 2) z := by
      have hqd : DifferentiableAt ℂ (q y₀) (k z) :=
        ((hq'.2 y₀).differentiableAt ((chartAt ℂ y₀).open_target.mem_nhds hkt))
      exact (hqd.comp z hka.differentiableAt).mul (hka.deriv.differentiableAt.pow 2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hsrc, htgt] with z' h2 h3
    rw [liftQDHol_eq h3]
    exact liftQD_eq_target_chart hq h3 (hG _) h2

end Thurston
