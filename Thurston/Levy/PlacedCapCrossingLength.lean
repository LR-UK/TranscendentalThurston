module

public import Thurston.Levy.HolomorphicPlacedCapChart
public import Thurston.Levy.CapLoopLength

@[expose] public section

/-! # A positive flat length bound for crossing a placed base cap -/

open Set Filter Function Metric Topology LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A nonvanishing limit on a compact annulus bounds the length of
any regular representative crossing the placed cap on the actual ray.
All chart and circle placements can be eventual on the same tail. -/
theorem eventually_crossing_length_bound_of_placed_cap
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {q : ∀ n, X n → ℂ → ℂ} (hq : ∀ n, IsHolQuadDiff (q n))
    (g : ∀ n, ℂ → X n) (α : ∀ n, C(Circle, X n))
    {U : Set ℂ} (hU : IsOpen U) {r mid R : ℝ} (hr : 0 ≤ r) (hrm : r < mid) (hmR : mid < R)
    (hK : closedBall (0 : ℂ) R \ ball 0 r ⊆ U)
    (hG : ∀ᶠ n in atTop, (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g n) z) ∧ InjOn (g n) U)
    (hα : ∀ᶠ n in atTop, range (α n) = g n '' sphere 0 mid)
    {a : ℂ → ℂ} (ha : ContinuousOn a U)
    (hane : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, a z ≠ 0)
    (hLim : TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g n) z z) a atTop U) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∃ e : OpenPartialHomeomorph (X n) ℂ,
      e.target = U ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (X n) ∧
      EqOn e.symm (g n) U ∧
      ∀ β : C(Circle, X n), IsRegularOnCapCollar e r R β → loopInt β (α n) ≠ 0 →
        δ ≤ phiLengthPath (q n) β.toBasedLoop := by
  let K := closedBall (0 : ℂ) R \ ball 0 r
  have hCompact : IsCompact K := (isCompact_closedBall 0 R).diff isOpen_ball
  have hs : sphere (0 : ℂ) mid ⊆ K := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (hz.le.trans hmR.le), fun hj =>
      hrm.not_ge (hz.symm ▸ (mem_ball_zero_iff.1 hj).le)⟩
  have hS : ((mid : ℝ) : ℂ) ∈ sphere (0 : ℂ) mid := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (hr.trans hrm.le)]
  have hne : K.Nonempty := ⟨mid, hs hS⟩
  obtain ⟨ε, hε, hεq⟩ := eventually_sqrt_norm_ge_on_compact_of_locallyUniform hU hCompact hK hne
    ha hane hLim
  let δ := ENNReal.ofReal (ε * min (mid - r) (R - mid))
  have hδ : 0 < δ := ENNReal.ofReal_pos.2 (mul_pos hε (lt_min (sub_pos.2 hrm) (sub_pos.2 hmR)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hG, hα, hεq] with n hg hLoop hb
  obtain ⟨e, heU, heInv, he⟩ := exists_holomorphic_chart_of_injOn hU (hne.mono hK) hg.1 hg.2
  refine ⟨e, heU, he, heInv, ?_⟩
  let p (z : ℂ) := pbQD (q n) (g n) z z
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (X n) :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hCov (y : X n) (z : ℂ) (hz : z ∈ e.target) (hY : e.symm z ∈ (chartAt ℂ y).source) :
      p z = q n y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2 := by
    have hEq : g n =ᶠ[𝓝 z] e.symm := by
      filter_upwards [hU.mem_nhds (heU ▸ hz)] with w hw
      exact (heInv hw).symm
    exact (pbQD_diagonal_congr_of_eventuallyEq hEq).trans (pbQD_diagonal_in_chart (hq n)
      (mdifferentiableAt_symm_of_mem_maximalAtlas he₁ hz) y hY)
  have hKs : K ⊆ e.target := heU.symm ▸ hK
  have hRng : range (α n) = e.symm '' sphere 0 mid := hLoop.trans (heInv.mono (hs.trans hK)).image_eq.symm
  intro β hReg hInt
  exact ofReal_radial_gap_le_phiLength_of_intersecting_cap e he₁ p hCov (α n) β hr hrm hmR hKs hRng
    hε.le hb hInt hReg

end Thurston
