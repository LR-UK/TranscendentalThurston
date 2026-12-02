module

public import Thurston.Cylinder.BackgroundMetric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LiZhongQC.Ch01.S09_AnalyticProperties

@[expose] public section

/-! # The background speed of a circle (Q0002 step L4(d), chain rule)

For a map `F` from a planar annulus to a Riemann surface, `‖DF(z)‖_{ds₀}` is the operator norm of
the real derivative of `F` from the Euclidean metric to `ds₀ = σ |dz|`, computed in the preferred
chart at `F z`. On the circle `θ ↦ F(e^{s+iθ})`, at any `θ` where the chart expression of `F` is
differentiable, the background speed is at most `e^s ‖DF‖_{ds₀}` (the circle has Euclidean speed
`e^s`).

* `bgDerivNorm`, `circle_speed_le`.
-/

open Set Complex Filter MeasureTheory LiZhongQC Topology
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The `ds₀`-norm `σ(F z) ‖D(φ ∘ F)(z)‖` of the real derivative of `F`, in the preferred chart at
`F z` (zero where the chart expression is not differentiable). -/
def bgDerivNorm (ψ : PartitionOfUnity Y Y) (F : ℂ → Y) (z : ℂ) : ℝ :=
  bgCoeff ψ (F z) (chartAt ℂ (F z) (F z)) * ‖fderiv ℝ (fun z' => chartAt ℂ (F z) (F z')) z‖

/-- **The background speed of a circle.** -/
theorem circle_speed_le {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {F : ℂ → Y} {s θ : ℝ}
    (hd : DifferentiableAt ℝ (fun z' => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F z'))
      (exp ((s : ℂ) + (θ : ℂ) * I))) :
    ENNReal.ofReal (bgCoeff ψ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
        (chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F (exp ((s : ℂ) + (θ : ℂ) * I))))) *
        ‖deriv (fun θ' : ℝ => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I)))
          (F (exp ((s : ℂ) + (θ' : ℂ) * I)))) θ‖ₑ ≤
      ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (bgDerivNorm ψ F (exp ((s : ℂ) + (θ : ℂ) * I))) := by
  set z := exp ((s : ℂ) + (θ : ℂ) * I) with hz
  set y := F z with hy
  set g : ℂ → ℂ := fun z' => chartAt ℂ y (F z') with hg
  set c : ℝ → ℂ := fun θ' => exp ((s : ℂ) + (θ' : ℂ) * I) with hc
  have hcd : HasDerivAt c (z * I) θ := by
    have h1 : HasDerivAt (fun θ' : ℝ => (s : ℂ) + (θ' : ℂ) * I) I θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const I).const_add (s : ℂ)
    simpa [hc, hz] using h1.cexp
  have hcomp : HasDerivAt (g ∘ c) (fderiv ℝ g z (z * I)) θ :=
    hd.hasFDerivAt.comp_hasDerivAt θ hcd
  have hderiv : deriv (fun θ' : ℝ => chartAt ℂ y (F (exp ((s : ℂ) + (θ' : ℂ) * I)))) θ =
      fderiv ℝ g z (z * I) := hcomp.deriv
  have hzn : ‖z * I‖ = Real.exp s := by
    rw [norm_mul, norm_I, mul_one, hz, norm_exp]; simp
  have hσ : 0 ≤ bgCoeff ψ y (chartAt ℂ y y) :=
    (bgCoeff_pos hψ y ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).le
  rw [hderiv, ← ofReal_norm, ← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_mul (Real.exp_pos s).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hop := (fderiv ℝ g z).le_opNorm (z * I)
  rw [hzn] at hop
  show bgCoeff ψ y (chartAt ℂ y y) * ‖fderiv ℝ g z (z * I)‖ ≤
    Real.exp s * (bgCoeff ψ y (chartAt ℂ y y) * ‖fderiv ℝ g z‖)
  calc bgCoeff ψ y (chartAt ℂ y y) * ‖fderiv ℝ g z (z * I)‖
      ≤ bgCoeff ψ y (chartAt ℂ y y) * (‖fderiv ℝ g z‖ * Real.exp s) := by gcongr
    _ = Real.exp s * (bgCoeff ψ y (chartAt ℂ y y) * ‖fderiv ℝ g z‖) := by ring

/-- The annulus coefficient `ρ_A(z) = ρ(φ F z) ‖D(φ ∘ F)(z)‖` of a density `ρ` (ANSWER Q0004), in
the preferred chart at `F z`. -/
def annulusCoeff (ρ : Y → ℂ → ℝ≥0∞) (F : ℂ → Y) (z : ℂ) : ℝ≥0∞ :=
  ρ (F z) (chartAt ℂ (F z) (F z)) * ‖fderiv ℝ (fun z' => chartAt ℂ (F z) (F z')) z‖ₑ

/-- **Domination of the background expression by the annulus coefficient**: if `w σ ≤ ρ` at every
point of every chart, then `w(F z) ‖DF(z)‖_{ds₀} ≤ ρ_A(z)`. -/
theorem mul_bgDerivNorm_le_annulusCoeff {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {w : Y → ℝ≥0∞} {ρ : Y → ℂ → ℝ≥0∞}
    (hdom : ∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) (F : ℂ → Y) (z : ℂ) :
    w (F z) * ENNReal.ofReal (bgDerivNorm ψ F z) ≤ annulusCoeff ρ F z := by
  set y := F z with hy
  have hys : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hzt : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hys
  have hσ : 0 ≤ bgCoeff ψ y (chartAt ℂ y y) := (bgCoeff_pos hψ y hzt).le
  have h := hdom y (chartAt ℂ y y) hzt
  rw [(chartAt ℂ y).left_inv hys] at h
  have hbg : bgDensity ψ y (chartAt ℂ y y) = ENNReal.ofReal (bgCoeff ψ y (chartAt ℂ y y)) :=
    indicator_of_mem hzt _
  rw [hbg] at h
  unfold bgDerivNorm annulusCoeff
  rw [← hy, ENNReal.ofReal_mul hσ, ofReal_norm, ← mul_assoc]
  exact mul_le_mul' h le_rfl


/-- Differentiability of a chart expression transfers to the preferred chart at the image point
(holomorphic chart transition). -/
theorem differentiableAt_prefChart_of_chart {F : ℂ → Y} {z : ℂ} (hF : ContinuousAt F z) {x : Y}
    (hx : F z ∈ (chartAt ℂ x).source)
    (hd : DifferentiableAt ℝ (fun z' => chartAt ℂ x (F z')) z) :
    DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z := by
  set y := F z with hy
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hxx : chartAt ℂ x y ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hx
  have hxy : (chartAt ℂ x).symm (chartAt ℂ x y) ∈ (chartAt ℂ y).source := by
    rw [(chartAt ℂ x).left_inv hx]; exact hyy
  have hτ : DifferentiableAt ℂ (chartTransition y x) (chartAt ℂ x y) :=
    (s23_transition y x hxx hxy).1
  have hev : (fun z' => chartAt ℂ y (F z')) =ᶠ[𝓝 z]
      chartTransition y x ∘ fun z' => chartAt ℂ x (F z') := by
    filter_upwards [hF.eventually ((chartAt ℂ x).open_source.mem_nhds hx)] with z' hz'
    show chartAt ℂ y (F z') = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x (F z')))
    rw [(chartAt ℂ x).left_inv hz']
  exact ((hτ.restrictScalars ℝ).comp z hd).congr_of_eventuallyEq hev

/-- **Differentiability a.e. in preferred charts.** If `F` is continuous on an open `U` and its
chart expressions are quasiconformal on `U ∩ F⁻¹(dom φ_x)`, then for almost every `z ∈ U` the
expression of `F` in the preferred chart at `F z` is differentiable at `z` (Li–Zhong
`thm9_3_differentiable_ae` on a countable subcover). -/
theorem ae_differentiableAt_prefChart {F : ℂ → Y} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContinuousOn F U)
    (hqc : ∀ x : Y, ∃ K : ℝ, IsKQC (fun z => chartAt ℂ x (F z)) (U ∩ F ⁻¹' (chartAt ℂ x).source) K) :
    ∀ᵐ z ∂(volume.restrict U), DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z := by
  set V : Y → Set ℂ := fun x => U ∩ F ⁻¹' (chartAt ℂ x).source with hV
  have hVo : ∀ x, IsOpen (V x) := fun x => hF.isOpen_inter_preimage hU (chartAt ℂ x).open_source
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hUV : U = ⋃ x ∈ T, V x := by
    rw [hTU]
    ext z
    refine ⟨fun hz => mem_iUnion.2 ⟨F z, hz, mem_chart_source ℂ (F z)⟩, fun hz => ?_⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact hx.1
  rw [hUV, ae_restrict_biUnion_iff V hTc]
  intro x _
  obtain ⟨K, hK⟩ := hqc x
  filter_upwards [thm9_3_differentiable_ae hK, ae_restrict_mem (hVo x).measurableSet] with z hz hzV
  exact differentiableAt_prefChart_of_chart (hF.continuousAt (hU.mem_nhds hzV.1)) hzV.2 hz

/-- **Differentiability a.e. in preferred charts, from the local hypothesis**: near each `z ∈ U`, the
expression of `F` in the preferred chart at `F z` is quasiconformal on an open neighbourhood. -/
theorem ae_differentiableAt_prefChart_loc {F : ℂ → Y} {U : Set ℂ}
    (hloc : ∀ z ∈ U, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧ N ⊆ F ⁻¹' (chartAt ℂ (F z)).source ∧
      ∃ K : ℝ, IsKQC (fun z' => chartAt ℂ (F z) (F z')) N K) :
    ∀ᵐ z ∂(volume.restrict U), DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z := by
  choose N hNo hzN hNsrc K hK using hloc
  set V : U → Set ℂ := fun p => N p p.2 with hV
  have hVo : ∀ p, IsOpen (V p) := fun p => hNo p p.2
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hUsub : U ⊆ ⋃ p ∈ T, V p := by
    rw [hTU]; intro z hz; exact mem_iUnion.2 ⟨⟨z, hz⟩, hzN z hz⟩
  refine ae_restrict_of_ae_restrict_of_subset hUsub ?_
  rw [ae_restrict_biUnion_iff V hTc]
  intro p _
  filter_upwards [thm9_3_differentiable_ae (hK p p.2), ae_restrict_mem (hVo p).measurableSet]
    with z hz hzV
  -- continuity of `F` at `z`: `F = φ⁻¹ ∘ (φ ∘ F)` near `z`
  set x := F p with hx
  have hgc : ContinuousAt (fun z' => chartAt ℂ x (F z')) z :=
    (hK p p.2).2.2.1.1.continuousAt ((hVo p).mem_nhds hzV)
  have hFz : F z ∈ (chartAt ℂ x).source := hNsrc p p.2 hzV
  have hFc : ContinuousAt F z := by
    have h1 : ContinuousAt (fun z' => (chartAt ℂ x).symm (chartAt ℂ x (F z'))) z :=
      ContinuousAt.comp (x := z) (f := fun z' => chartAt ℂ x (F z'))
        ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hFz)) hgc
    refine h1.congr ?_
    filter_upwards [(hVo p).mem_nhds hzV] with z' hz'
    exact (chartAt ℂ x).left_inv (hNsrc p p.2 hz')
  exact differentiableAt_prefChart_of_chart hFc hFz hz

/-- A density family whose transformation law holds at every point (not only a.e.). The densities
built from `σ` and `|q|^{1/2}` (and their suprema and multiples) are exact. -/
def IsExactDensityFamily (ρ : Y → ℂ → ℝ≥0∞) : Prop :=
  ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target → (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
    ρ x z = ρ y (chartTransition y x z) * ‖deriv (chartTransition y x) z‖ₑ

/-- Left multiplication by a complex scalar scales the operator norm. -/
theorem norm_mul_comp (c : ℂ) (T : ℂ →L[ℝ] ℂ) :
    ‖(ContinuousLinearMap.mul ℝ ℂ c).comp T‖ = ‖c‖ * ‖T‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', norm_mul]
    rw [mul_assoc]; gcongr; exact T.le_opNorm v
  · by_cases hc : c = 0
    · simp [hc]
    · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
      rw [← le_div_iff₀' hc']
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc']
      have := ((ContinuousLinearMap.mul ℝ ℂ c).comp T).le_opNorm v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', norm_mul] at this
      linarith [mul_comm ‖T v‖ ‖c‖]

/-- **Chart independence of the annulus coefficient** (ANSWER Q0004, step (d3)): for an exact density
family, the coefficient computed in any chart at `x` containing `F z` equals `annulusCoeff`. -/
theorem annulusCoeff_chart {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ) {F : ℂ → Y} {z : ℂ}
    (hF : ContinuousAt F z) {x : Y} (hx : F z ∈ (chartAt ℂ x).source) :
    ρ x (chartAt ℂ x (F z)) * ‖fderiv ℝ (fun z' => chartAt ℂ x (F z')) z‖ₑ =
      annulusCoeff ρ F z := by
  set y := F z with hy
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  set w := chartAt ℂ x y with hw
  have hwt : w ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hx
  have hwy : (chartAt ℂ x).symm w ∈ (chartAt ℂ y).source := by
    rw [hw, (chartAt ℂ x).left_inv hx]; exact hyy
  set τ := chartTransition y x with hτ
  have hτw : τ w = chartAt ℂ y y := by
    show chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x y)) = _
    rw [(chartAt ℂ x).left_inv hx]
  obtain ⟨hτd, -⟩ := s23_transition y x hwt hwy
  have hyz : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hzx : (chartAt ℂ y).symm (chartAt ℂ y y) ∈ (chartAt ℂ x).source := by
    rw [(chartAt ℂ y).left_inv hyy]; exact hx
  have hτ'd := (s23_transition x y hyz hzx).1
  set fx : ℂ → ℂ := fun z' => chartAt ℂ x (F z') with hfx
  set fy : ℂ → ℂ := fun z' => chartAt ℂ y (F z') with hfy
  have hev : ∀ᶠ z' in 𝓝 z, F z' ∈ (chartAt ℂ x).source ∧ F z' ∈ (chartAt ℂ y).source :=
    (hF.eventually ((chartAt ℂ x).open_source.mem_nhds hx)).and
      (hF.eventually ((chartAt ℂ y).open_source.mem_nhds hyy))
  have hyx : fy =ᶠ[𝓝 z] τ ∘ fx := by
    filter_upwards [hev] with z' hz'
    show chartAt ℂ y (F z') = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x (F z')))
    rw [(chartAt ℂ x).left_inv hz'.1]
  have hxy : fx =ᶠ[𝓝 z] chartTransition x y ∘ fy := by
    filter_upwards [hev] with z' hz'
    show chartAt ℂ x (F z') = chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y (F z')))
    rw [(chartAt ℂ y).left_inv hz'.2]
  have hlaw := hρ x y w hwt hwy
  rw [show chartTransition y x w = chartAt ℂ y y from hτw] at hlaw
  unfold annulusCoeff
  rw [← hy, hlaw, mul_assoc]
  congr 1
  by_cases hd : DifferentiableAt ℝ fx z
  · have hcomp : HasFDerivAt (τ ∘ fx)
        ((ContinuousLinearMap.mul ℝ ℂ (deriv τ w)).comp (fderiv ℝ fx z)) z := by
      have h1 : HasFDerivAt τ (ContinuousLinearMap.mul ℝ ℂ (deriv τ w)) (fx z) :=
        (hτd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm, hτ])
      exact h1.comp z hd.hasFDerivAt
    rw [(hcomp.congr_of_eventuallyEq hyx).fderiv, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      norm_mul_comp, ENNReal.ofReal_mul (norm_nonneg _)]
  · have hny : ¬ DifferentiableAt ℝ fy z := fun hdy =>
      hd (((hτ'd.restrictScalars ℝ).comp z hdy).congr_of_eventuallyEq hxy)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hny]
    simp

/-- `ds₀` is an exact density family. -/
theorem isExactDensityFamily_bgDensity {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) : IsExactDensityFamily (bgDensity ψ) :=
  fun x y z hz hzy => by
    have hτz : chartTransition y x z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
    simp only [bgDensity, indicator_of_mem hz, indicator_of_mem hτz]
    rw [bgCoeff_law hψ x y hz hzy, ENNReal.ofReal_mul (bgCoeff_pos hψ y hτz).le, ofReal_norm]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem IsExactDensityFamily.const_mul {ρ : Y → ℂ → ℝ≥0∞} (hρ : IsExactDensityFamily ρ)
    (c : ℝ≥0∞) : IsExactDensityFamily (fun x z => c * ρ x z) := fun x y z hz hzy => by
  show c * ρ x z = c * ρ y _ * _
  rw [hρ x y z hz hzy, mul_assoc]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem isExactDensityFamily_iSup {ι : Sort*} {ρ : ι → Y → ℂ → ℝ≥0∞}
    (hρ : ∀ j, IsExactDensityFamily (ρ j)) : IsExactDensityFamily (fun x z => ⨆ j, ρ j x z) :=
  fun x y z hz hzy => by
    rw [ENNReal.iSup_mul]
    exact iSup_congr fun j => hρ j x y z hz hzy
end Thurston
