module

public import Thurston.Analysis.HolomorphicBranches
public import Thurston.Analysis.BranchNormal

@[expose] public section

/-! # Pushforward of a finite-area quadratic differential over one target disc -/

open Set Function Metric Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The actual inverse branches on a target disc give an integrable holomorphic coefficient
by summing the pullbacks, with area at most the area on the source. -/
theorem exists_holomorphic_pushforward_on_disc {V : Set Y} (hV : IsOpen V) {G : Y → X}
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {u : ℂ → X}
    (hu : ∀ z ∈ ball z₀ R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u z)
    (hui : InjOn u (ball z₀ R))
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) :
    let D := ball z₀ R
    let ι := (fun y : V => G y) ⁻¹' {u z₀}
    ∃ b : ι → ℂ → Y,
      (∀ i, (∀ z ∈ D, b i z ∈ V ∧ G (b i z) = u z) ∧ InjOn (b i) D) ∧
      Pairwise (Disjoint on fun i => b i '' D) ∧
      (⋃ i, b i '' D) = V ∩ G ⁻¹' (u '' D) ∧
      (let f : ℂ → ℂ := fun z => ∑' i, pbQD q (b i) z z
       DifferentiableOn ℂ f D ∧ IntegrableOn f D ∧
       (∫⁻ z in D, ‖f z‖ₑ) ≤ quadDiffNorm q) := by
  intro D ι
  let a : D := ⟨z₀, mem_ball_self hR⟩
  have : ContractibleSpace D := (convex_ball z₀ R).contractibleSpace ⟨z₀, mem_ball_self hR⟩
  have : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  have : Countable ι := hcov.countable_fibre (u z₀)
  obtain ⟨b, hb, hd, hU⟩ := exists_holomorphic_inverse_branches hV hcov hG
    isOpen_ball hu hui a
  have hbd i z hz := (hb i).1 z hz |>.2.1
  have hArea : (∑' i, ∫⁻ z in D, ‖pbQD q (b i) z z‖ₑ) ≤ quadDiffNorm q := by
    simpa only [ofReal_norm] using tsum_lintegral_pbQD_le_quadDiffNorm hq b
      (fun _ => isOpen_ball) hbd (fun i => (hb i).2) hd
  have hsum := differentiableOn_integrableOn_tsum_of_branch_areas
    (fun i => differentiableOn_pbQD_diagonal hq isOpen_ball (hbd i))
    (ne_top_of_le_ne_top hfin hArea)
  exact ⟨b, fun i => ⟨fun z hz => ⟨((hb i).1 z hz).1, ((hb i).1 z hz).2.2⟩, (hb i).2⟩,
    hd, hU, hsum.1, hsum.2.1, hsum.2.2.trans hArea⟩

end Thurston

