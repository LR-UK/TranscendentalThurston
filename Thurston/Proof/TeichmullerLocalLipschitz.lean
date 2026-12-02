module

public import Thurston.Proof.TeichStretchRegularity
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-! # Local Lipschitz regularity of marked Teichmüller maps -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff NNReal

namespace Thurston

/-- Analytic coordinates with nonzero derivative preserve the
local Lipschitz property, including at a zero of the differential. -/
theorem exists_lipschitzOnWith_of_analytic_coordinate_comp
    {F B G : ℂ → ℂ} {x : ℂ} (hF : ContinuousAt F x)
    (hB : AnalyticAt ℂ B (F x)) (hB' : deriv B (F x) ≠ 0)
    (hG : ContinuousAt G x)
    (hL : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K G U)
    (he : ∀ᶠ z in 𝓝 x, B (F z) = G z) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U := by
  let C := hB.hasStrictDerivAt.localInverse B (deriv B (F x)) (F x) hB'
  have hC : AnalyticAt ℂ C (B (F x)) := hB.analyticAt_localInverse hB'
  have hCD : ContDiffAt ℝ 1 C (G x) := by
    rw [← he.self_of_nhds]
    exact hC.contDiffAt.restrict_scalars ℝ
  obtain ⟨K, U, hU, hc⟩ := hCD.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hg⟩ := hL
  have hEq : ∀ᶠ z in 𝓝 x, C (G z) = F z := by
    filter_upwards [he, hF.eventually (hB.hasStrictDerivAt.eventually_left_inverse hB')] with z hz hleft
    rw [← hz]
    exact hleft
  let W := (V ∩ G ⁻¹' U) ∩ {z | C (G z) = F z}
  have hW : W ∈ 𝓝 x := inter_mem (inter_mem hV (hG.preimage_mem_nhds hU)) hEq
  refine ⟨K * L, W, hW, ?_⟩
  have hComp : LipschitzOnWith (K * L) (C ∘ G) W :=
    hc.comp (hg.mono fun _ hz => hz.1.1) (fun _ hz => hz.1.2)
  intro a ha b hb
  have h := hComp ha hb
  change edist (C (G a)) (C (G b)) ≤ _ at h
  rwa [ha.2, hb.2] at h

variable {X Y : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A nonzero holomorphic quadratic differential has finite nonnegative
order at each point of the punctured surface. -/
theorem exists_finite_quadDiff_order {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hne : q ≠ 0) (x : X) : ∃ m : ℕ, IsZeroOfOrder q x m := by
  have hA : AnalyticAt ℂ (q x) (chartAt ℂ x x) :=
    (hq.2 x).analyticAt ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  have hn : analyticOrderAt (q x) (chartAt ℂ x x) ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hZero
    have hFreq := s26u_frequently_regular hq hne x
    have hNot : ∀ᶠ w in 𝓝[≠] chartAt ℂ x x, q x w ≠ 0 :=
      s26u_eventually_ne_zero hq x (mem_chart_target ℂ x) (by
        simpa only [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hFreq)
    obtain ⟨w, hw, hz⟩ := (hNot.and (hZero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw hz
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hn
  exact ⟨m, by simp only [IsZeroOfOrder, hA.meromorphicOrderAt_eq, ← hm, ENat.map_natCast]⟩

/-- The local chart expression of a Teichmüller map is Lipschitz
in a neighbourhood of every point, even at a zero. -/
theorem exists_lipschitzOnWith_localMapExpr_of_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (h : IsTeichmullerMap f q r k) (x : X) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (chartAt ℂ x x), LipschitzOnWith K (localMapExpr f x) U := by
  obtain ⟨m, hm⟩ := exists_finite_quadDiff_order h.initial h.initial_ne x
  obtain ⟨A, B, hA, hB, he⟩ := s26d_b_zero_local h x m hm
  let z := chartAt ℂ x x
  let F := localMapExpr f x
  have hCenter : F z = chartAt ℂ (f x) (f x) := (s23_h_center f x).2
  have hF : ContinuousAt F z := by
    have hS := (s23_h_center f x).1
    have h₁ : ContinuousAt (f ∘ (chartAt ℂ x).symm) z :=
      f.continuous.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hS.1)
    exact (ContinuousAt.comp (f := f ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ (f x)).continuousAt hS.2) h₁)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_teichStretchZero h.k_nonneg h.k_lt_one m
  obtain ⟨L, U, hU, hL⟩ := (hA.1.contDiffAt.restrict_scalars ℝ
    (n := (1 : ℕ∞ω))).exists_lipschitzOnWith
  have hB₁ : AnalyticAt ℂ B (F z) := by rw [hCenter]; exact hB.1
  have hB₂ : deriv B (F z) ≠ 0 := by rw [hCenter]; exact hB.2.2.1
  exact exists_lipschitzOnWith_of_analytic_coordinate_comp hF hB₁ hB₂
    (hK.continuous.continuousAt.comp hA.1.continuousAt)
    ⟨K * L, U, hU, hK.comp_lipschitzOnWith hL⟩ he

end Thurston