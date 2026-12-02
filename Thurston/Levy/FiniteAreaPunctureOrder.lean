module

public import Thurston.Levy.FiniteAreaCusp
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

/-! # Meromorphic order of finite-area coefficients at the filled ends -/

open Set Filter Metric Topology MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold
noncomputable section
namespace Thurston

/-- The coefficient in a holomorphic puncture chart is meromorphic
at its missing centre, with order at least minus one. -/
theorem meromorphic_order_of_finite_area_puncture_chart_at
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {p : ℂ} {R : ℝ} (hR : 0 < R)
    {e : ℂ → Y} (he : ∀ z ∈ ball p R \ {p}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball p R \ {p})) :
    let F (z : ℂ) := pbQD q e z z
    MeromorphicAt F p ∧ ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F p := by
  intro F
  obtain ⟨b, r, hr, hEq⟩ := exists_simple_pole_of_finite_area_puncture_chart_at hq hfin hR he hei
  let J (z : ℂ) := b / (z - p)
  have hJ : MeromorphicAt J p := (MeromorphicAt.const b p).div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hRan : AnalyticAt ℂ r p := hr.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hE : F =ᶠ[𝓝[≠] p] J + r := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hR)),
      self_mem_nhdsWithin] with z hz hn
    simpa only [F, J, Pi.add_apply] using hEq z ⟨hz, hn⟩
  have hOrd : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt J p := by
    change _ ≤ meromorphicOrderAt ((fun _ : ℂ => b) / fun z => z - p) p
    rw [meromorphicOrderAt_div (MeromorphicAt.const b p) (by fun_prop),
      meromorphicOrderAt_id_sub_const, meromorphicOrderAt_const p b]
    split_ifs <;> norm_num
  have hNeg : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (show (-1 : ℤ) ≤ 0 by decide)
  refine ⟨(hJ.add hRan.meromorphicAt).congr hE.symm, ?_⟩
  rw [meromorphicOrderAt_congr hE]
  exact (le_min hOrd (hNeg.trans hRan.meromorphicOrderAt_nonneg)).trans
    (meromorphicOrderAt_add hJ hRan.meromorphicAt)

/-- The order bound in a puncture chart centred at zero. -/
theorem meromorphic_order_of_finite_area_puncture_chart
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    {e : ℂ → Y} (he : ∀ z ∈ ball (0 : ℂ) R \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball (0 : ℂ) R \ {0})) :
    let F (z : ℂ) := pbQD q e z z
    MeromorphicAt F 0 ∧ ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F 0 :=
  meromorphic_order_of_finite_area_puncture_chart_at hq hfin hR he hei

end Thurston