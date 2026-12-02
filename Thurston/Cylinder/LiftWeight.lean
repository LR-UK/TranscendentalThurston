module

public import Thurston.Cylinder.DyadicWeight
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # Dyadic weights of the lifted differential on `Y` (ANSWER Q0010, route (B))

The ratio `|q|^{1/2}/σ` and the dyadic weight need only the transformation law and continuity at the
points of the supports, not a globally holomorphic `q`. For the lifted differential these hold on
the holomorphy locus of `G` (`liftQD_law`, `continuousAt_liftQD`).

* `qRatio_chart_of_law`, `continuousAt_qRatio_of_local`,
  `lowerSemicontinuous_dyadicWeight_of_local`, `dyadicWeight_mul_le_of_law`.
* `continuousAt_qRatio_liftQD`, `lowerSemicontinuous_dyadicWeight_liftQD`, `dyadicWeight_mul_le_liftQD`.
-/

open Set Filter Topology LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u v

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {ψ : PartitionOfUnity Y Y}

/-- The transformation law of `q` at the point `p`, read from the preferred chart into `x`. -/
def QLawAt (q : Y → ℂ → ℂ) (p x : Y) : Prop :=
  q p (chartAt ℂ p p) = q x (chartTransition x p (chartAt ℂ p p)) *
    deriv (chartTransition x p) (chartAt ℂ p p) ^ 2

/-- **Chart independence of `|q|^{1/2}/σ` from the law at the point.** -/
theorem qRatio_chart_of_law (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} {x p : Y} (hp : p ∈ (chartAt ℂ x).source) (hlaw : QLawAt q p x) :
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
  rw [hlaw, bgCoeff_law hψ p x hz hzx, hτ, norm_mul, norm_pow,
    Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_div_mul_right _ _ hne

/-- **Continuity of `|q|^{1/2}/σ` from local hypotheses.** -/
theorem continuousAt_qRatio_of_local (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} {p₀ : Y} (hlaw : ∀ᶠ p in 𝓝 p₀, QLawAt q p p₀)
    (hqc : ContinuousAt (q p₀) (chartAt ℂ p₀ p₀)) : ContinuousAt (qRatio ψ q) p₀ := by
  have hpx : p₀ ∈ (chartAt ℂ p₀).source := mem_chart_source ℂ p₀
  have hev : (fun p => Real.sqrt ‖q p₀ (chartAt ℂ p₀ p)‖ / bgCoeff ψ p₀ (chartAt ℂ p₀ p))
      =ᶠ[𝓝 p₀] qRatio ψ q := by
    filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds hpx, hlaw] with p hp hl
    exact (qRatio_chart_of_law hψ hp hl).symm
  refine ContinuousAt.congr ?_ hev
  have hzt : chartAt ℂ p₀ p₀ ∈ (chartAt ℂ p₀).target := (chartAt ℂ p₀).map_source hpx
  have hchart : ContinuousAt (chartAt ℂ p₀) p₀ := (chartAt ℂ p₀).continuousAt hpx
  have hσc : ContinuousAt (bgCoeff ψ p₀) (chartAt ℂ p₀ p₀) :=
    (bgCoeff_continuousOn hψ p₀).continuousAt ((chartAt ℂ p₀).open_target.mem_nhds hzt)
  exact ((hqc.comp hchart).norm.sqrt).div (hσc.comp hchart) (bgCoeff_pos hψ p₀ hzt).ne'

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Lower semicontinuity of the dyadic weight** from continuity of the ratio on the supports. -/
theorem lowerSemicontinuous_dyadicWeight_of_local {q : Y → ℂ → ℂ} {W : ℕ → Set Y}
    (hW : ∀ j, IsOpen (W j)) (hc : ∀ j, ∀ p ∈ W j, ContinuousAt (qRatio ψ q) p) :
    LowerSemicontinuous (dyadicWeight ψ q W) :=
  lowerSemicontinuous_iSup fun j => lowerSemicontinuous_indicator_of_continuousOn (hW j)
    fun p hp => ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (hc j p hp))

/-- **Domination `w σ ≤ ρ`** from the law on the supports. -/
theorem dyadicWeight_mul_le_of_law (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : Y → ℂ → ℂ} (W : ℕ → Set Y) (hlaw : ∀ j, ∀ p ∈ W j, ∀ x, p ∈ (chartAt ℂ x).source →
      QLawAt q p x) {x : Y} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    dyadicWeight ψ q W ((chartAt ℂ x).symm z) * ENNReal.ofReal (bgCoeff ψ x z) ≤
      dyadicDensity q W x z := by
  have hzs : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hσ : 0 < bgCoeff ψ x z := bgCoeff_pos hψ x hz
  rw [dyadicWeight, ENNReal.iSup_mul]
  refine iSup_le fun j => ?_
  by_cases hW : (chartAt ℂ x).symm z ∈ W j
  · rw [indicator_of_mem hW]
    have hratio : qRatio ψ q ((chartAt ℂ x).symm z) * bgCoeff ψ x z = Real.sqrt ‖q x z‖ := by
      rw [qRatio_chart_of_law hψ hzs (hlaw j _ hW x hzs), (chartAt ℂ x).right_inv hz]
      field_simp
    refine le_trans (le_of_eq ?_) (le_dyadicDensity q W hz hW)
    have h2 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hq0 : 0 ≤ qRatio ψ q ((chartAt ℂ x).symm z) := by
      rw [qRatio_chart_of_law hψ hzs (hlaw j _ hW x hzs)]
      exact div_nonneg (Real.sqrt_nonneg _) (bgCoeff_pos hψ x ((chartAt ℂ x).map_source hzs)).le
    rw [← ENNReal.ofReal_mul (mul_nonneg h2.le hq0), mul_assoc, hratio, ENNReal.ofReal_mul h2.le,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  · rw [indicator_of_notMem hW, zero_mul]
    exact bot_le

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The lifted differential obeys the law at every point where `G` is holomorphic. -/
theorem qLawAt_liftQD {q : X → ℂ → ℂ} {G : Y → X} {p : Y} (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (x : Y) (hp : p ∈ (chartAt ℂ x).source) : QLawAt (liftQD q G) p x := by
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpp
  have hs : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hpp
  exact liftQD_law hz (by rw [hs]; exact hp) (by rw [hs]; exact hG)


/-- **Continuity of `|q~|^{1/2}/σ`** for the lifted differential where `G` is holomorphic nearby. -/
theorem continuousAt_qRatio_liftQD (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {p : Y}
    (hev : ∀ᶠ p' in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p') :
    ContinuousAt (qRatio ψ (liftQD q G)) p := by
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  refine continuousAt_qRatio_of_local hψ ?_ ?_
  · filter_upwards [hev, (chartAt ℂ p).open_source.mem_nhds hpp] with p' h1 h2
    exact qLawAt_liftQD h1 p h2
  · have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpp
    refine continuousAt_liftQD hq hz ?_
    have hc : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p) :=
      (chartAt ℂ p).continuousAt_symm hz
    have : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hpp
    have hev2 : ∀ᶠ y in 𝓝 ((chartAt ℂ p).symm (chartAt ℂ p p)), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y := by
      rw [this]; exact hev
    exact hc.eventually hev2
/-- **Dyadic weights of the lifted differential are lower semicontinuous** (supports open, inside the
holomorphy locus). -/
theorem lowerSemicontinuous_dyadicWeight_liftQD (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {W : ℕ → Set Y} (hW : ∀ j, IsOpen (W j))
    (hG : ∀ j, ∀ p ∈ W j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    LowerSemicontinuous (dyadicWeight ψ (liftQD q G) W) := by
  refine lowerSemicontinuous_dyadicWeight_of_local hW fun j p hp => ?_
  have hev : ∀ᶠ p' in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p' :=
    Filter.mem_of_superset ((hW j).mem_nhds hp) fun p' hp' => hG j p' hp'
  have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  refine continuousAt_qRatio_of_local hψ ?_ ?_
  · filter_upwards [hev, (chartAt ℂ p).open_source.mem_nhds hpp] with p' h1 h2
    exact qLawAt_liftQD h1 p h2
  · have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hpp
    refine continuousAt_liftQD hq hz ?_
    have hc : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p) :=
      (chartAt ℂ p).continuousAt_symm hz
    have : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hpp
    have hev2 : ∀ᶠ y in 𝓝 ((chartAt ℂ p).symm (chartAt ℂ p p)), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y := by
      rw [this]; exact hev
    exact hc.eventually hev2

/-- **Domination for the lifted differential.** -/
theorem dyadicWeight_mul_le_liftQD (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {q : X → ℂ → ℂ} {G : Y → X} (W : ℕ → Set Y)
    (hG : ∀ j, ∀ p ∈ W j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) {x : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    dyadicWeight ψ (liftQD q G) W ((chartAt ℂ x).symm z) * ENNReal.ofReal (bgCoeff ψ x z) ≤
      dyadicDensity (liftQD q G) W x z :=
  dyadicWeight_mul_le_of_law hψ W (fun j p hp x' hx' => qLawAt_liftQD (hG j p hp) x' hx') hz

end Thurston
