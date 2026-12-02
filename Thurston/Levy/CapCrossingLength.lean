module

public import LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-! # A positive flat crossing distance on a regular cap annulus -/

open Set Filter Metric Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

/-- Covariance of the coefficient gives the same density times speed in
a chart from the maximal atlas and in the preferred chart. -/
theorem density_speed_in_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {q : X → ℂ → ℂ} (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (p : ℂ → ℂ) (y : X)
    {c : ℝ → X} {u : ℝ} (hc : ContinuousAt c u)
    (h₁ : c u ∈ e.source) (h₂ : c u ∈ (chartAt ℂ y).source)
    (hcov : p (e (c u)) = q y (chartAt ℂ y (c u)) *
      deriv (chartAt ℂ y ∘ e.symm) (e (c u)) ^ 2) :
    phiDensity p (e (c u)) * ‖deriv (fun v => e (c v)) u‖ₑ =
      phiDensity (q y) (chartAt ℂ y (c u)) * ‖deriv (fun v => chartAt ℂ y (c v)) u‖ₑ := by
  let a := chartAt ℂ y
  have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas y
  have he' : e.symm (e (c u)) = c u := e.left_inv h₁
  have ha' : a.symm (a (c u)) = c u := a.left_inv h₂
  have hT : DifferentiableAt ℂ (a ∘ e.symm) (e (c u)) :=
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiffAt_of_mem_maximalAtlas ha (show e.symm (e (c u)) ∈ a.source by rwa [he'])).mdifferentiableAt
        one_ne_zero).comp _
        ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source h₁)).mdifferentiableAt one_ne_zero))
  have hS : DifferentiableAt ℂ (e ∘ a.symm) (a (c u)) :=
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiffAt_of_mem_maximalAtlas he (show a.symm (a (c u)) ∈ e.source by rwa [ha'])).mdifferentiableAt
        one_ne_zero).comp _
        ((contMDiffAt_symm_of_mem_maximalAtlas ha (a.map_source h₂)).mdifferentiableAt one_ne_zero))
  have hforward : (fun v => a (c v)) =ᶠ[𝓝 u] (a ∘ e.symm) ∘ fun v => e (c v) := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds h₁)] with v hv
    exact congrArg a (e.left_inv hv).symm
  have hback : (fun v => e (c v)) =ᶠ[𝓝 u] (e ∘ a.symm) ∘ fun v => a (c v) := by
    filter_upwards [hc.preimage_mem_nhds (a.open_source.mem_nhds h₂)] with v hv
    exact congrArg e (a.left_inv hv).symm
  change phiDensity p (e (c u)) * ‖deriv (fun v => e (c v)) u‖ₑ =
    phiDensity (q y) (a (c u)) * ‖deriv (fun v => a (c v)) u‖ₑ
  by_cases hd : DifferentiableAt ℝ (fun v => e (c v)) u
  · have hder : deriv (fun v => a (c v)) u =
        deriv (a ∘ e.symm) (e (c u)) * deriv (fun v => e (c v)) u := by
      rw [hforward.deriv_eq]
      exact (hT.hasDerivAt.comp u hd.hasDerivAt).deriv
    simp only [phiDensity]
    rw [hder, hcov, norm_mul, norm_pow, Real.sqrt_mul (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _), eNorm_mul,
      ofReal_norm, mul_assoc]
  · have hd' : ¬ DifferentiableAt ℝ (fun v => a (c v)) u := by
      intro hg
      exact hd ((hS.hasDerivAt.comp u hg.hasDerivAt).differentiableAt.congr_of_eventuallyEq hback)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
    simp

/-- The length integral in any conformal chart bounds the intrinsic flat
length below, provided the coefficient is expressed in that chart. -/
theorem chart_lintegral_le_phiLengthOn_in_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b) (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2)
    {s t : ℝ} (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ e.source) :
    (∫⁻ u in Ioo s t, phiDensity p (e (γ.extend u)) *
      ‖deriv (fun v : ℝ => e (γ.extend v)) u‖ₑ) ≤ phiLengthOn q γ s t := by
  classical
  let G (u : ℝ) := phiDensity p (e (γ.extend u)) * ‖deriv (fun v : ℝ => e (γ.extend v)) u‖ₑ
  unfold phiLengthOn
  refine le_iInf fun n => le_iInf fun τ => le_iInf fun y => le_iInf fun hτ => ?_
  obtain ⟨hstart, hend, hmono, hpiece⟩ := hτ
  have hle := s26n_lintegral_le_sum G n τ hmono
  rw [hstart, hend] at hle
  refine hle.trans (Finset.sum_le_sum fun i _ => ?_)
  apply le_of_eq
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu' : u ∈ Icc s t :=
    ⟨hstart ▸ (hmono (Fin.zero_le i.castSucc)).trans hu.1.le,
      hend ▸ hu.2.le.trans (hmono (Fin.le_last i.succ))⟩
  have h₁ := hsrc u hu'
  have h₂ := (hpiece i).1 ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  apply density_speed_in_chart e he p (y i) γ.continuous_extend.continuousAt h₁ h₂
  have h := hcov (y i) (e (γ.extend u)) (e.map_source h₁) (by rwa [e.left_inv h₁])
  rwa [e.left_inv h₁] at h

/-- A path crossing from radius `r` to radius `R` in a chart with flat
density at least `δ` has length at least `δ |R - r|`. The segment can be
part of a longer path on the marked surface. -/
theorem ofReal_abs_radial_gap_le_phiLengthPath_in_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} {a b : X}
    (γ : Path a b) (e : OpenPartialHomeomorph X ℂ)
    (heAtlas : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2) {s t r R δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hδ : 0 ≤ δ)
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ e.source)
    (hρ : ∀ u ∈ Icc s t, δ ≤ Real.sqrt ‖p (e (γ.extend u))‖)
    (hr : ‖e (γ.extend s)‖ = r) (hR : ‖e (γ.extend t)‖ = R)
    {K : ℝ≥0} (hK : LipschitzOnWith K (fun u => e (γ.extend u)) (Icc s t)) :
    ENNReal.ofReal (δ * |R - r|) ≤ phiLengthPath q γ := by
  let c (u : ℝ) := e (γ.extend u)
  let d := if r ≤ R then δ else -δ
  have hd : |d| = δ := by
    dsimp [d]
    split <;> simp [abs_of_nonneg hδ]
  let G (z : ℂ) := d * ‖z‖
  have hG : ∀ z : ℂ, ∀ ε : ℝ, 0 < ε → ∃ η > 0, ∀ w : ℂ, ‖w - z‖ < η →
      |G w - G z| ≤ ((fun _ : ℂ => δ) z + ε) * ‖w - z‖ := by
    intro z ε hε
    refine ⟨1, one_pos, fun w _ => ?_⟩
    rw [show G w - G z = d * (‖w‖ - ‖z‖) by dsimp [G]; ring, abs_mul, hd]
    calc δ * |‖w‖ - ‖z‖| ≤ δ * ‖w - z‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hδ
      _ ≤ (δ + ε) * ‖w - z‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (norm_nonneg _)
  have hp := s25e_potential continuous_const (fun _ => hδ)
    (show Continuous G from continuous_const.mul continuous_norm) hG hst hK
  have he : G (c t) - G (c s) = δ * |R - r| := by
    change d * ‖e (γ.extend t)‖ - d * ‖e (γ.extend s)‖ = _
    rw [hr, hR]
    dsimp [d]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.2 (lt_of_not_ge h).le)]
      ring
  rw [he] at hp
  refine hp.trans (le_trans ?_ (le_trans (chart_lintegral_le_phiLengthOn_in_chart γ e heAtlas p hcov hsrc) ?_))
  · apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    simp only [phiDensity]
    gcongr
    exact hρ u ⟨hu.1.le, hu.2.le⟩
  · have ha : phiLengthOn q γ s t ≤ phiLengthOn q γ 0 t :=
      le_trans le_add_self (s25i_split_ge γ hs hst)
    exact ha.trans (le_trans le_self_add (s25i_split_ge γ (hs.trans hst) ht))

/-- If a path segment lies in one chart, its integral in that chart is a
lower bound for the surface length defined using arbitrary subdivisions. -/
theorem chart_lintegral_le_phiLengthOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : X}
    (γ : Path a b) (x : X) {s t : ℝ}
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ (chartAt ℂ x).source) :
    (∫⁻ u in Ioo s t, phiDensity (q x) (chartAt ℂ x (γ.extend u)) *
      ‖deriv (fun v : ℝ => chartAt ℂ x (γ.extend v)) u‖ₑ) ≤ phiLengthOn q γ s t :=
  chart_lintegral_le_phiLengthOn_in_chart γ (chartAt ℂ x)
    (IsManifold.chart_mem_maximalAtlas x) (q x)
    (fun y _ hz hy => s26u_law hq x y hz hy) hsrc

/-- A path crossing from radius `r` to radius `R` in a chart with flat
density at least `δ` has length at least `δ |R - r|`. The segment can be
part of a longer path on the marked surface. -/
theorem ofReal_abs_radial_gap_le_phiLengthPath
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : X}
    (γ : Path a b) (x : X) {s t r R δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hδ : 0 ≤ δ)
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ (chartAt ℂ x).source)
    (hρ : ∀ u ∈ Icc s t, δ ≤ Real.sqrt ‖q x (chartAt ℂ x (γ.extend u))‖)
    (hr : ‖chartAt ℂ x (γ.extend s)‖ = r) (hR : ‖chartAt ℂ x (γ.extend t)‖ = R)
    {K : ℝ≥0} (hK : LipschitzOnWith K (fun u => chartAt ℂ x (γ.extend u)) (Icc s t)) :
    ENNReal.ofReal (δ * |R - r|) ≤ phiLengthPath q γ :=
  ofReal_abs_radial_gap_le_phiLengthPath_in_chart γ (chartAt ℂ x)
    (IsManifold.chart_mem_maximalAtlas x) (q x)
    (fun y _ hz hy => s26u_law hq x y hz hy) hs hst ht hδ hsrc hρ hr hR hK

/-- The signed radial gap also gives a lower length bound. -/
theorem ofReal_radial_gap_le_phiLengthPath
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : X}
    (γ : Path a b) (x : X) {s t r R δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hδ : 0 ≤ δ)
    (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ (chartAt ℂ x).source)
    (hρ : ∀ u ∈ Icc s t, δ ≤ Real.sqrt ‖q x (chartAt ℂ x (γ.extend u))‖)
    (hr : ‖chartAt ℂ x (γ.extend s)‖ = r) (hR : ‖chartAt ℂ x (γ.extend t)‖ = R)
    {K : ℝ≥0} (hK : LipschitzOnWith K (fun u => chartAt ℂ x (γ.extend u)) (Icc s t)) :
    ENNReal.ofReal (δ * (R - r)) ≤ phiLengthPath q γ :=
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_abs_self _) hδ)).trans
    (ofReal_abs_radial_gap_le_phiLengthPath hq γ x hs hst ht hδ hsrc hρ hr hR hK)

/-- A locally uniform limit bounded away from zero on a fixed compact
annulus gives a uniform positive lower bound for the approximating flat
densities there. -/
theorem eventually_sqrt_norm_ge_on_compact_of_locallyUniform
    {F : ℕ → ℂ → ℂ} {q : ℂ → ℂ} {U K : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hKne : K.Nonempty)
    (hq : ContinuousOn q U) (hqne : ∀ z ∈ K, q z ≠ 0)
    (h : TendstoLocallyUniformlyOn F q atTop U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z ∈ K, δ ≤ Real.sqrt ‖F n z‖ := by
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne (hq.norm.mono hKU)
  let a := ‖q z₀‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.2 (hqne z₀ hz₀))
  refine ⟨Real.sqrt a, Real.sqrt_pos.2 ha, ?_⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 h K hKU hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu a ha] with n hn z hz
  apply Real.sqrt_le_sqrt
  have hd := hn z hz
  rw [dist_eq_norm] at hd
  have hdiff := norm_sub_norm_le (q z) (F n z)
  have hz' : ‖q z₀‖ ≤ ‖q z‖ := hmin hz
  dsimp only [a] at hd ⊢
  linarith

end Thurston
