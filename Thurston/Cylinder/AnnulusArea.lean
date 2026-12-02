module

public import Thurston.Analysis.MeasurableBranchArea

@[expose] public section

/-! # The `q`-area of an embedded domain is at most `‖q‖` (Stage 5.2, upper test metric)

Let `e : ℂ → X` be holomorphic and injective on an open set `U ⊆ ℂ`, and `q` a holomorphic
quadratic differential on `X`. Write `e^* q` in the coordinate `z` of `ℂ` (`pbQD q e z z`).

**Theorem** (`lintegral_pbQD_le_quadDiffNorm`). `∫_U |e^* q| ≤ ‖q‖`.

For an embedded annulus `A` this is the area bound in the single-class upper test
(`curveMod_mul_sq_le`) for the metric `|q|^{1/2}`: its pullback `ρ_A = |A^* q|^{1/2}` has area at
most `‖q‖`.

**Proof.** Cover `U` by countably many chart pieces `U ∩ e⁻¹(source of the chart at e z_n)` and
make them disjoint. On each piece, change base point by the transformation law (`pbQD_law`; the
charts of `ℂ` are the identity), then change variables (`lintegral_pbQD_eq`). The images are
disjoint chart pieces of `X`, which carry at most `‖q‖` (`tsum_lintegral_le_quadDiffNorm`).
-/

universe v

open Set Filter Function MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type v} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The pulled-back area of an embedded domain is the sum of the areas over
a countable chart partition of its image. -/
theorem exists_chart_pieces_pullback_area {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X}
    {U : Set ℂ} (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hinj : InjOn e U) :
    ∃ (Q : ℕ → Set X) (p : ℕ → X), Pairwise (Disjoint on Q) ∧
      (∀ n, Q n ⊆ e '' U) ∧ (∀ n, Q n ⊆ (chartAt ℂ (p n)).source) ∧
      (∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) ∧
      (∫⁻ z in U, ENNReal.ofReal ‖pbQD q e z z‖) =
        ∑' n, ∫⁻ y in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖q (p n) y‖ :=
  exists_chart_pieces_pullback_area_on hq hU hed hinj hU.measurableSet subset_rfl

/-- The pulled-back area summed over a countable disjoint family of embedded domains
is bounded by the area of the differential. -/
theorem tsum_lintegral_pbQD_le_quadDiffNorm {ι : Type*} [Countable ι]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (e : ι → ℂ → X)
    {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i))
    (hed : ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z)
    (hinj : ∀ i, InjOn (e i) (U i)) (hd : Pairwise (Disjoint on fun i => e i '' U i)) :
    (∑' i, ∫⁻ z in U i, ENNReal.ofReal ‖pbQD q (e i) z z‖) ≤ quadDiffNorm q :=
  tsum_lintegral_pbQD_le_quadDiffNorm_on hq e hU
    (fun i => (hU i).measurableSet) (fun _ => subset_rfl) hed hinj hd

/-- The pulled-back area of one embedded domain is bounded by the area of the differential. -/
theorem lintegral_pbQD_le_quadDiffNorm {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X}
    {U : Set ℂ} (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hinj : InjOn e U) :
    ∫⁻ z in U, ENNReal.ofReal ‖pbQD q e z z‖ ≤ quadDiffNorm q := by
  obtain ⟨Q, p, hd, -, hs, hm, heq⟩ := exists_chart_pieces_pullback_area hq hU hed hinj
  rw [heq]
  exact tsum_lintegral_le_quadDiffNorm hq hd hs hm

end Thurston
