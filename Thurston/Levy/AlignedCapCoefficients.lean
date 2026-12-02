module

public import Thurston.Analysis.ParametrisedPullbackComposition

@[expose] public section

/-! # The cap power model for aligned limiting differentials -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- A global proportional pullback identity can be read in any
holomorphic parametrisation of a covering patch. -/
theorem pbQD_diagonal_eq_of_cover_alignment
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {c : ℂ} (hAlign : ∀ y, ∀ w ∈ pbDom G univ y, r y w = c * pbQD q G y w)
    {b : ℂ → Y} {z : ℂ} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) :
    pbQD r b z z = c * pbQD q (G ∘ b) z z := by
  let y := b z
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hw : chartAt ℂ y y ∈ pbDom G univ y :=
    chart_mem_pbDom hy (mem_univ y) (mem_chart_source ℂ (G y))
  have he : liftQD q G y (chartAt ℂ y y) = pbQD q G y (chartAt ℂ y y) := by
    simp only [liftQD, pbQD, pbLocal, Function.comp_def, (chartAt ℂ y).left_inv hy]
  rw [pbQD_diagonal_in_chart hr hb y hy, pbQD_diagonal_comp_eq_liftQD hq hb (hG y) y hy]
  change r y (chartAt ℂ y y) * _ = c * (liftQD q G y (chartAt ℂ y y) * _)
  rw [he, hAlign y _ hw, mul_assoc]

/-- Over compatible power charts the earlier and later cap
coefficients differ by the power pullback and the ratio of the
global alignment constants. -/
theorem cap_coefficients_eq_power_of_cover_alignment
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {s : Z → ℂ → ℂ} (hs : IsHolQuadDiff s)
    {G : Y → X} (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {H : Z → X} (hH : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x)
    {c d : ℂ} (hc : c ≠ 0)
    (hrAlign : ∀ y, ∀ w ∈ pbDom G univ y, r y w = c * pbQD q G y w)
    (hsAlign : ∀ x, ∀ w ∈ pbDom H univ x, s x w = d * pbQD q H x w)
    {a : ℂ → Y} {b : ℂ → Z} {k : ℕ} {z : ℂ}
    (ha : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a (z ^ k))
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hProj : H ∘ b =ᶠ[𝓝 z] (G ∘ a) ∘ (fun w : ℂ => w ^ k)) :
    pbQD s b z z = d / c * (pbQD r a (z ^ k) (z ^ k) * deriv (fun w : ℂ => w ^ k) z ^ 2) := by
  let τ (w : ℂ) := w ^ k
  have hτ : DifferentiableAt ℂ τ z := differentiableAt_id.pow k
  have he := pbQD_diagonal_comp_complex hq (b := G ∘ a) hτ ((hG (a (z ^ k))).comp _ ha)
  rw [pbQD_diagonal_eq_of_cover_alignment hq hs hH hsAlign hb,
    pbQD_diagonal_congr_of_eventuallyEq hProj, he,
    pbQD_diagonal_eq_of_cover_alignment hq hr hG hrAlign ha]
  field_simp [hc]
  rfl

end Thurston