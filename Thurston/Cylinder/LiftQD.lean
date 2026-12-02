module

public import Thurston.Cylinder.ExactDensity

@[expose] public section

/-! # The lifted differential in preferred target charts (ANSWER Q0007)

For `G : Y → X` holomorphic near a point and a quadratic differential `q` on `X`, the coefficient of
`G^* q` in the chart at `y`, computed with the preferred chart at the *image point*:
`liftQD q G y z = q_{G x}(φ_{G x}(G x)) · (∂_z (φ_{G x} ∘ G ∘ φ_y⁻¹))²`, `x = φ_y⁻¹ z`.

Unlike `pbQD` (chart at `G y`), this family obeys the transformation law in every pair of charts at
every point where `G` is holomorphic (chain rule), so the flat density `1_W |G^* q|^{1/2}` with `W`
inside the holomorphy locus is exact on `Y` (extension by zero off `W`).

* `liftQD`, `liftQD_law`.
* `isExactDensityFamily_flatDensity_of_law`, `isExactDensityFamily_flatDensity_liftQD`: the lifted
  flat density is exact on `Y`.
* `liftQD_eq_target_chart`, `continuousAt_liftQD`, `isDensityFamily_flatDensity_liftQD`: change of
  target chart, continuity, and the density-family property (measurability).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The lifted differential in the preferred chart at the image point. -/
def liftQD (q : X → ℂ → ℂ) (G : Y → X) (y : Y) (z : ℂ) : ℂ :=
  q (G ((chartAt ℂ y).symm z)) (chartAt ℂ (G ((chartAt ℂ y).symm z)) (G ((chartAt ℂ y).symm z))) *
    deriv (fun z' => chartAt ℂ (G ((chartAt ℂ y).symm z)) (G ((chartAt ℂ y).symm z'))) z ^ 2

/-- **The transformation law of the lifted differential** at points where `G` is holomorphic. -/
theorem liftQD_law {q : X → ℂ → ℂ} {G : Y → X} {x y : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hzy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ x).symm z)) :
    liftQD q G x z = liftQD q G y (chartTransition y x z) *
      deriv (chartTransition y x) z ^ 2 := by
  set p := (chartAt ℂ x).symm z with hp
  set τ := chartTransition y x with hτ
  have hτz : τ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (τ z) = p := (chartAt ℂ y).left_inv hzy
  have hps : p ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  obtain ⟨hτd, -⟩ := s23_transition y x hz hzy
  set g : ℂ → ℂ := fun z' => chartAt ℂ (G p) (G ((chartAt ℂ y).symm z')) with hg
  -- the chart expression in `x` is the one in `y` composed with `τ`, near `z`
  have hev : (fun z' => chartAt ℂ (G p) (G ((chartAt ℂ x).symm z'))) =ᶠ[𝓝 z] g ∘ τ := by
    have hO : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
      (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source
    filter_upwards [hO.mem_nhds ⟨hz, hzy⟩] with z' hz'
    show chartAt ℂ (G p) (G ((chartAt ℂ x).symm z')) =
      chartAt ℂ (G p) (G ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z'))))
    rw [(chartAt ℂ y).left_inv hz'.2]
  have hgd : DifferentiableAt ℂ g (τ z) := by
    have hGp : G p ∈ (chartAt ℂ (G p)).source := mem_chart_source ℂ (G p)
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ y).symm) (τ z) := by
      refine (mdifferentiableAt_atlas (chart_mem_atlas ℂ (G p)) ?_).comp (τ z)
        (MDifferentiableAt.comp (τ z) ?_ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hτz))
      · show G ((chartAt ℂ y).symm (τ z)) ∈ _; rw [hsymm]; exact hGp
      · rw [hsymm]; exact hG
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hderiv : deriv (fun z' => chartAt ℂ (G p) (G ((chartAt ℂ x).symm z'))) z =
      deriv g (τ z) * deriv τ z := by
    rw [hev.deriv_eq]
    exact deriv_comp z hgd hτd
  unfold liftQD
  rw [← hp, hderiv, hsymm]
  ring


omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Exactness from a law on `W`**: `1_W |q|^{1/2}` is exact whenever `q` obeys the transformation
law at the points of `W` (no global holomorphy; extension by zero off `W`). -/
theorem isExactDensityFamily_flatDensity_of_law {q : Y → ℂ → ℂ} {W : Set Y}
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → (chartAt ℂ x).symm z ∈ W →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2) :
    IsExactDensityFamily (flatDensity q W) := by
  intro x y z hz hzy
  set τ := chartTransition y x with hτ
  have hτz : τ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (τ z) = (chartAt ℂ x).symm z := (chartAt ℂ y).left_inv hzy
  by_cases hzW : (chartAt ℂ x).symm z ∈ W
  · have h1 : z ∈ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} := ⟨hz, hzW⟩
    have h2 : τ z ∈ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
      ⟨hτz, by rw [hsymm]; exact hzW⟩
    simp only [flatDensity, indicator_of_mem h1, indicator_of_mem h2]
    rw [hlaw x y z hz hzy hzW, norm_mul, norm_pow, Real.sqrt_mul (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  · have h1 : z ∉ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} :=
      fun h => hzW h.2
    have h2 : τ z ∉ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
      fun h => hzW (by rw [← hsymm]; exact h.2)
    simp only [flatDensity, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

/-- **The lifted flat density is exact** on `Y` when `G` is holomorphic on `W` (ANSWER Q0007:
built on the regular locus, extended by zero). -/
theorem isExactDensityFamily_flatDensity_liftQD {q : X → ℂ → ℂ} {G : Y → X} {W : Set Y}
    (hG : ∀ p ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    IsExactDensityFamily (flatDensity (liftQD q G) W) :=
  isExactDensityFamily_flatDensity_of_law fun _ _ _ hz hzy hzW =>
    liftQD_law hz hzy (hG _ hzW)

/-- **Change of target chart**: for holomorphic `q` and `G` holomorphic at `p = φ_x⁻¹ z`, the lifted
coefficient can be computed in any chart `y₀` containing `G p`. -/
theorem liftQD_eq_target_chart {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {x : Y} {y₀ : X}
    {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ x).symm z))
    (hy₀ : G ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y₀).source) :
    liftQD q G x z = q y₀ (chartAt ℂ y₀ (G ((chartAt ℂ x).symm z))) *
      deriv (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) z ^ 2 := by
  set p := (chartAt ℂ x).symm z with hp
  set gp := G p with hgp
  set w := chartAt ℂ gp gp with hw
  have hgps : gp ∈ (chartAt ℂ gp).source := mem_chart_source ℂ gp
  have hwt : w ∈ (chartAt ℂ gp).target := (chartAt ℂ gp).map_source hgps
  have hwy : (chartAt ℂ gp).symm w ∈ (chartAt ℂ y₀).source := by
    rw [hw, (chartAt ℂ gp).left_inv hgps]; exact hy₀
  set σ := chartTransition y₀ gp with hσ
  have hσw : σ w = chartAt ℂ y₀ gp := by
    show chartAt ℂ y₀ ((chartAt ℂ gp).symm (chartAt ℂ gp gp)) = _
    rw [(chartAt ℂ gp).left_inv hgps]
  obtain ⟨hσd, -⟩ := s23_transition y₀ gp hwt hwy
  have hlaw := s26u_law hq gp y₀ hwt hwy
  rw [show chartTransition y₀ gp w = chartAt ℂ y₀ gp from hσw] at hlaw
  set h : ℂ → ℂ := fun z' => chartAt ℂ gp (G ((chartAt ℂ x).symm z')) with hh
  have hps : p ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hGc : ContinuousAt (fun z' => G ((chartAt ℂ x).symm z')) z :=
    hG.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hz)
  have hev : (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) =ᶠ[𝓝 z] σ ∘ h := by
    filter_upwards [hGc.eventually ((chartAt ℂ gp).open_source.mem_nhds hgps)] with z' hz'
    show chartAt ℂ y₀ (G ((chartAt ℂ x).symm z')) =
      chartAt ℂ y₀ ((chartAt ℂ gp).symm (chartAt ℂ gp (G ((chartAt ℂ x).symm z'))))
    rw [(chartAt ℂ gp).left_inv hz']
  have hhd : DifferentiableAt ℂ h z := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ gp ∘ G ∘ (chartAt ℂ x).symm) z :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ gp) hgps).comp z
        (hG.comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz))
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hhz : h z = w := rfl
  have hderiv : deriv (fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z'))) z =
      deriv σ w * deriv h z := by
    rw [hev.deriv_eq, ← hhz]
    exact deriv_comp z (by rw [hhz]; exact hσd) hhd
  unfold liftQD
  rw [← hp, ← hgp, hderiv, hlaw]
  ring

/-- **Continuity of the lifted coefficient** where `G` is holomorphic near the point. -/
theorem continuousAt_liftQD {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {x : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target)
    (hG : ∀ᶠ z' in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ x).symm z')) :
    ContinuousAt (liftQD q G x) z := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : X, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  set y₀ := G ((chartAt ℂ x).symm z) with hy₀
  have hGc : ContinuousAt (fun z' => G ((chartAt ℂ x).symm z')) z :=
    hG.self_of_nhds.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hz)
  have hsrc : ∀ᶠ z' in 𝓝 z, G ((chartAt ℂ x).symm z') ∈ (chartAt ℂ y₀).source :=
    hGc.eventually ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀))
  have htgt : ∀ᶠ z' in 𝓝 z, z' ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).open_target.mem_nhds hz
  set k : ℂ → ℂ := fun z' => chartAt ℂ y₀ (G ((chartAt ℂ x).symm z')) with hk
  have hkd : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ k z' := by
    filter_upwards [hG, hsrc, htgt] with z' h1 h2 h3
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y₀) h2).comp z'
        (h1.comp z' (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) h3)))
  have hka : AnalyticAt ℂ k z := Complex.analyticAt_iff_eventually_differentiableAt.2 hkd
  have hkt : k z ∈ (chartAt ℂ y₀).target := (chartAt ℂ y₀).map_source (mem_chart_source ℂ y₀)
  have hcont : ContinuousAt (fun z' => q y₀ (k z') * deriv k z' ^ 2) z := by
    have hqc : ContinuousAt (q y₀) (k z) :=
      ((hq'.2 y₀).continuousOn).continuousAt ((chartAt ℂ y₀).open_target.mem_nhds hkt)
    exact (hqc.comp hka.continuousAt).mul (hka.deriv.continuousAt.pow 2)
  refine hcont.congr ?_
  filter_upwards [hG, hsrc, htgt] with z' h1 h2 h3
  exact (liftQD_eq_target_chart hq h3 h1 h2).symm

/-- **The lifted flat density is a density family** (measurable and exact) for open `W` on which `G`
is holomorphic. -/
theorem isDensityFamily_flatDensity_liftQD {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    {W : Set Y} (hW : IsOpen W) (hG : ∀ p ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    IsDensityFamily (flatDensity (liftQD q G) W) := by
  classical
  refine ⟨fun x => ?_, fun x y => Filter.Eventually.of_forall fun z hz hzy =>
    isExactDensityFamily_flatDensity_liftQD hG x y z hz hzy⟩
  set T := {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} with hT
  have hTo : IsOpen T := (chartAt ℂ x).isOpen_inter_preimage_symm hW
  have hc : ContinuousOn (fun z => ENNReal.ofReal (Real.sqrt ‖liftQD q G x z‖)) T := fun z hz =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousAt_liftQD hq hz.1 (by
        have hsym : ∀ᶠ z' in 𝓝 z, (chartAt ℂ x).symm z' ∈ W :=
          ((chartAt ℂ x).continuousAt_symm hz.1).preimage_mem_nhds (hW.mem_nhds hz.2)
        filter_upwards [hsym] with z' hz' using hG _ hz')).norm.sqrt)).continuousWithinAt
  have e : flatDensity (liftQD q G) W x =
      T.indicator (fun z => ENNReal.ofReal (Real.sqrt ‖liftQD q G x z‖)) := rfl
  rw [e, ← Set.piecewise_eq_indicator]
  exact hc.measurable_piecewise continuousOn_const hTo.measurableSet
end Thurston
