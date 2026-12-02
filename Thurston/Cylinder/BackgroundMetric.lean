module

public import Thurston.Cylinder.DyadicDensity

@[expose] public section

/-! # The background length element `ds₀` (Stage 5.2, Q0002 step L1)

On a paracompact Riemann surface, take a continuous partition of unity `ψ_i` subordinate to the chart
sources (`PartitionOfUnity.exists_isSubordinate`). Set

  `σ_x(z) = ∑ᶠ i, ψ_i(φ_x⁻¹ z) · |(φ_i ∘ φ_x⁻¹)'(z)|`,

so that `ds₀ = σ |dz|` is a continuous, positive conformal length element.

* `bgCoeff_continuousOn`: `σ_x` is continuous on the chart target (local finiteness and analytic
  chart transitions).
* `bgCoeff_pos`: `σ_x > 0` on the target.
* `bgCoeff_law`: the overlap law `σ_x(z) = σ_y(τ z) · |τ'(z)|` (chain rule).
-/

open Set Filter Topology MeasureTheory LiZhongQC Function
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The real coefficient of `ds₀` in the chart at `x`. -/
def bgCoeff (ψ : PartitionOfUnity Y Y) (x : Y) (z : ℂ) : ℝ :=
  ∑ᶠ i, ψ i ((chartAt ℂ x).symm z) * ‖deriv (chartTransition i x) z‖

variable {ψ : PartitionOfUnity Y Y}

/-- The transition derivative is continuous where the partition function is supported. -/
theorem continuousAt_term (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (i x : Y) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (chartAt ℂ x).target) :
    ContinuousAt (fun z => ψ i ((chartAt ℂ x).symm z) * ‖deriv (chartTransition i x) z‖) z₀ := by
  set p₀ := (chartAt ℂ x).symm z₀ with hp₀
  have hsymm : ContinuousAt (chartAt ℂ x).symm z₀ := (chartAt ℂ x).continuousAt_symm hz₀
  by_cases hp : p₀ ∈ tsupport (ψ i)
  · have hpi : p₀ ∈ (chartAt ℂ i).source := hψ i hp
    set N := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ i).source with hN
    have hNo : IsOpen N := (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ i).open_source
    have hdiff : DifferentiableOn ℂ (chartTransition i x) N := fun w hw =>
      (s23_transition i x hw.1 hw.2).1.differentiableWithinAt
    have han : AnalyticAt ℂ (chartTransition i x) z₀ :=
      hdiff.analyticAt (hNo.mem_nhds ⟨hz₀, hpi⟩)
    exact ((ψ i).continuous.continuousAt.comp hsymm).mul han.deriv.continuousAt.norm
  · have hev : ∀ᶠ z in 𝓝 z₀, ψ i ((chartAt ℂ x).symm z) * ‖deriv (chartTransition i x) z‖ = 0 := by
      have h0 := (notMem_tsupport_iff_eventuallyEq.1 hp)
      filter_upwards [hsymm.eventually h0] with z hz
      simp [hz]
    exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun z hz => hz.symm)

/-- **Continuity of `σ_x` on the chart target.** -/
theorem bgCoeff_continuousOn (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (x : Y) :
    ContinuousOn (bgCoeff ψ x) (chartAt ℂ x).target := by
  classical
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  set p₀ := (chartAt ℂ x).symm z₀ with hp₀
  have hsymm : ContinuousAt (chartAt ℂ x).symm z₀ := (chartAt ℂ x).continuousAt_symm hz₀
  obtain ⟨t, ht, hfin⟩ := ψ.locallyFinite p₀
  set I := hfin.toFinset with hI
  have hev : bgCoeff ψ x =ᶠ[𝓝 z₀]
      fun z => ∑ i ∈ I, ψ i ((chartAt ℂ x).symm z) * ‖deriv (chartTransition i x) z‖ := by
    filter_upwards [hsymm.eventually ht] with z hz
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe, hI, Set.Finite.mem_toFinset]
    refine ⟨(chartAt ℂ x).symm z, ?_, hz⟩
    intro h0
    exact hi (by simp [h0])
  refine ContinuousAt.congr ?_ hev.symm
  exact tendsto_finsetSum I fun i _ => continuousAt_term hψ i x hz₀

/-- **Positivity of `σ_x`.** -/
theorem bgCoeff_pos (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (x : Y) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : 0 < bgCoeff ψ x z := by
  obtain ⟨i, hi⟩ := ψ.exists_pos (mem_univ ((chartAt ℂ x).symm z))
  have hpi : (chartAt ℂ x).symm z ∈ (chartAt ℂ i).source :=
    hψ i (subset_tsupport _ (ne_of_gt hi))
  have hd := (s23_transition i x hz hpi).2
  have hterm : 0 < ψ i ((chartAt ℂ x).symm z) * ‖deriv (chartTransition i x) z‖ :=
    mul_pos hi (norm_pos_iff.2 hd)
  refine lt_of_lt_of_le hterm ?_
  refine single_le_finsum (f := fun j => ψ j ((chartAt ℂ x).symm z) *
    ‖deriv (chartTransition j x) z‖) i ?_ fun j => mul_nonneg (ψ.nonneg j _) (norm_nonneg _)
  refine (ψ.locallyFinite.point_finite ((chartAt ℂ x).symm z)).subset fun j hj => ?_
  intro h0
  apply hj
  show ψ j ((chartAt ℂ x).symm z) * ‖deriv (chartTransition j x) z‖ = 0
  rw [show ψ j ((chartAt ℂ x).symm z) = 0 from h0, zero_mul]

/-- **The overlap law** `σ_x(z) = σ_y(τ z) · |τ'(z)|`, `τ = chartTransition y x`. -/
theorem bgCoeff_law (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (x y : Y) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hzy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source) :
    bgCoeff ψ x z = bgCoeff ψ y (chartTransition y x z) * ‖deriv (chartTransition y x) z‖ := by
  set τ := chartTransition y x with hτ
  set p := (chartAt ℂ x).symm z with hp
  have hτz : τ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
  have hsymm : (chartAt ℂ y).symm (τ z) = p := (chartAt ℂ y).left_inv hzy
  have hτd := (s23_transition y x hz hzy).1
  unfold bgCoeff
  rw [hsymm, finsum_mul]
  refine finsum_congr fun i => ?_
  by_cases hpi : p ∈ (chartAt ℂ i).source
  · -- chain rule: `τ_{ix} = τ_{iy} ∘ τ` near `z`
    have hτi := (s23_transition i y hτz (by rw [hsymm]; exact hpi)).1
    have hev : chartTransition i x =ᶠ[𝓝 z] chartTransition i y ∘ τ := by
      have hN : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
        (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source
      filter_upwards [hN.mem_nhds ⟨hz, hzy⟩] with w hw
      show chartAt ℂ i ((chartAt ℂ x).symm w) =
        chartAt ℂ i ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm w)))
      rw [(chartAt ℂ y).left_inv hw.2]
    rw [hev.deriv_eq, deriv_comp z hτi hτd, norm_mul, ← mul_assoc]
  · have h0 : ψ i p = 0 := by
      by_contra h
      exact hpi (hψ i (subset_tsupport _ h))
    have h0' : ψ i ((chartAt ℂ x).symm z) = 0 := h0
    rw [h0', zero_mul]
    rw [zero_mul, zero_mul]

/-- The background density `ds₀ = σ |dz|` as an `[0, ∞]`-valued chart family (zero off the
targets). -/
def bgDensity (ψ : PartitionOfUnity Y Y) : Y → ℂ → ℝ≥0∞ := fun x =>
  (chartAt ℂ x).target.indicator fun z => ENNReal.ofReal (bgCoeff ψ x z)

/-- **`ds₀` is a density family.** -/
theorem isDensityFamily_bgDensity (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) :
    IsDensityFamily (bgDensity ψ) := by
  classical
  refine ⟨fun x => ?_, fun x y => Eventually.of_forall fun z hz hzy => ?_⟩
  · have e : bgDensity ψ x = (chartAt ℂ x).target.piecewise
        (fun z => ENNReal.ofReal (bgCoeff ψ x z)) (fun _ => 0) := by
      funext z
      by_cases hz : z ∈ (chartAt ℂ x).target
      · simp [bgDensity, hz]
      · simp [bgDensity, hz]
    rw [e]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (bgCoeff_continuousOn hψ x)).measurable_piecewise
      continuousOn_const (chartAt ℂ x).open_target.measurableSet
  · have hτz : chartTransition y x z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
    simp only [bgDensity, indicator_of_mem hz, indicator_of_mem hτz]
    rw [bgCoeff_law hψ x y hz hzy, ENNReal.ofReal_mul (bgCoeff_pos hψ y hτz).le, ofReal_norm]

/-- The ratio `|q|^{1/2} / σ` in the preferred chart at `p`. -/
def qRatio (ψ : PartitionOfUnity Y Y) (q : Y → ℂ → ℂ) (p : Y) : ℝ :=
  Real.sqrt ‖q p (chartAt ℂ p p)‖ / bgCoeff ψ p (chartAt ℂ p p)

/-- **The ratio `|q|^{1/2}/σ` is chart independent**: `q` and `σ²` pick up the same factor `|τ'|²`. -/
theorem qRatio_chart (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {q : Y → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {x p : Y} (hp : p ∈ (chartAt ℂ x).source) :
    qRatio ψ q p = Real.sqrt ‖q x (chartAt ℂ x p)‖ / bgCoeff ψ x (chartAt ℂ x p) := by
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpp
  have hzx : (chartAt ℂ p).symm (chartAt ℂ p p) ∈ (chartAt ℂ x).source := by
    rw [(chartAt ℂ p).left_inv hpp]; exact hp
  have hτ : chartTransition x p (chartAt ℂ p p) = chartAt ℂ x p := by
    show chartAt ℂ x ((chartAt ℂ p).symm (chartAt ℂ p p)) = _
    rw [(chartAt ℂ p).left_inv hpp]
  have hne : ‖deriv (chartTransition x p) (chartAt ℂ p p)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (s23_transition x p hz hzx).2
  unfold qRatio
  rw [s26u_law hq p x hz hzx, bgCoeff_law hψ p x hz hzx, hτ, norm_mul, norm_pow,
    Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_div_mul_right _ _ hne

/-- **The ratio `|q|^{1/2}/σ` is continuous.** -/
theorem continuousAt_qRatio (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (p₀ : Y) : ContinuousAt (qRatio ψ q) p₀ := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : Y, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  set x := p₀ with hx
  have hpx : p₀ ∈ (chartAt ℂ x).source := mem_chart_source ℂ p₀
  have hev : (fun p => Real.sqrt ‖q x (chartAt ℂ x p)‖ / bgCoeff ψ x (chartAt ℂ x p)) =ᶠ[𝓝 p₀]
      qRatio ψ q := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hpx] with p hp
    exact (qRatio_chart hψ hq hp).symm
  refine ContinuousAt.congr ?_ hev
  have hzt : chartAt ℂ x p₀ ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hpx
  have hchart : ContinuousAt (chartAt ℂ x) p₀ := (chartAt ℂ x).continuousAt hpx
  have hqc : ContinuousAt (q x) (chartAt ℂ x p₀) :=
    ((hq'.2 x).continuousOn).continuousAt ((chartAt ℂ x).open_target.mem_nhds hzt)
  have hσc : ContinuousAt (bgCoeff ψ x) (chartAt ℂ x p₀) :=
    (bgCoeff_continuousOn hψ x).continuousAt ((chartAt ℂ x).open_target.mem_nhds hzt)
  exact ((hqc.comp hchart).norm.sqrt).div (hσc.comp hchart) (bgCoeff_pos hψ x hzt).ne'

/-- **The background speed is chart independent**: `σ_x(φ_x Γ) |(φ_x ∘ Γ)'|` at `r` equals its value
in the preferred chart at `Γ r` (exact transformation law of `σ`, chain rule). -/
theorem bg_speed_chart {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {Γ : ℝ → Y} {r : ℝ}
    (hΓ : ContinuousAt Γ r) {x : Y} (hx : Γ r ∈ (chartAt ℂ x).source) :
    ENNReal.ofReal (bgCoeff ψ x (chartAt ℂ x (Γ r))) *
        ‖deriv (fun r' => chartAt ℂ x (Γ r')) r‖ₑ =
      ENNReal.ofReal (bgCoeff ψ (Γ r) (chartAt ℂ (Γ r) (Γ r))) *
        ‖deriv (fun r' => chartAt ℂ (Γ r) (Γ r')) r‖ₑ := by
  set y := Γ r with hy
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  set z₀ := chartAt ℂ y y with hz₀
  have hz₀t : z₀ ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hz₀x : (chartAt ℂ y).symm z₀ ∈ (chartAt ℂ x).source := by
    rw [hz₀, (chartAt ℂ y).left_inv hyy]; exact hx
  set τ := chartTransition x y with hτ
  have hτz : τ z₀ = chartAt ℂ x y := by
    show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y y)) = _
    rw [(chartAt ℂ y).left_inv hyy]
  obtain ⟨hτd, hτne⟩ := s23_transition x y hz₀t hz₀x
  -- the reverse transition
  have hxx : chartAt ℂ x y ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hx
  have hxy : (chartAt ℂ x).symm (chartAt ℂ x y) ∈ (chartAt ℂ y).source := by
    rw [(chartAt ℂ x).left_inv hx]; exact hyy
  have hτ'd := (s23_transition y x hxx hxy).1
  set fx : ℝ → ℂ := fun r' => chartAt ℂ x (Γ r') with hfx
  set fy : ℝ → ℂ := fun r' => chartAt ℂ y (Γ r') with hfy
  have hev : ∀ᶠ r' in 𝓝 r, Γ r' ∈ (chartAt ℂ x).source ∧ Γ r' ∈ (chartAt ℂ y).source :=
    (hΓ.eventually ((chartAt ℂ x).open_source.mem_nhds hx)).and
      (hΓ.eventually ((chartAt ℂ y).open_source.mem_nhds hyy))
  have hxy_eq : fx =ᶠ[𝓝 r] τ ∘ fy := by
    filter_upwards [hev] with r' hr'
    show chartAt ℂ x (Γ r') = chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y (Γ r')))
    rw [(chartAt ℂ y).left_inv hr'.2]
  have hyx_eq : fy =ᶠ[𝓝 r] chartTransition y x ∘ fx := by
    filter_upwards [hev] with r' hr'
    show chartAt ℂ y (Γ r') = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x (Γ r')))
    rw [(chartAt ℂ x).left_inv hr'.1]
  have hlaw := bgCoeff_law hψ y x hz₀t hz₀x
  rw [show chartTransition x y z₀ = chartAt ℂ x y from hτz] at hlaw
  rw [hlaw, ENNReal.ofReal_mul (bgCoeff_pos hψ x hxx).le, ofReal_norm, mul_assoc]
  congr 1
  by_cases hd : DifferentiableAt ℝ fy r
  · have hcomp : HasDerivAt (τ ∘ fy) (deriv τ z₀ * deriv fy r) r := by
      have := hτd.hasDerivAt
      exact this.comp r hd.hasDerivAt
    rw [(hcomp.congr_of_eventuallyEq hxy_eq).deriv, eNorm_mul]
  · have hnx : ¬ DifferentiableAt ℝ fx r := by
      intro hdx
      apply hd
      have h1 : DifferentiableAt ℂ (chartTransition y x) (fx r) := hτ'd
      exact ((h1.hasDerivAt.comp r hdx.hasDerivAt).differentiableAt).congr_of_eventuallyEq
        hyx_eq
    rw [deriv_zero_of_not_differentiableAt hnx, deriv_zero_of_not_differentiableAt hd]
    simp
variable [T2Space Y] [ParacompactSpace Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Existence of the background length element**: a partition of unity subordinate to the chart
sources. -/
theorem exists_bgPartition : ∃ ψ : PartitionOfUnity Y Y, ψ.IsSubordinate fun i => (chartAt ℂ i).source :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun i => (chartAt ℂ i).open_source)
    fun p _ => mem_iUnion.2 ⟨p, mem_chart_source ℂ p⟩

end Thurston
