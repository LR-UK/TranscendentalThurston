module

public import Thurston.Topology.CompactPathPlacements
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Lifting compactly placed charts through the chosen sheet -/

open Set Filter Function Topology
noncomputable section

namespace Thurston

/-- Continuing a section along a path in its chart ends at the section's
value at the other endpoint. -/
theorem monodromy_image_path_through_section
    {D B E : Type*} [TopologicalSpace D] [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} (hp : IsCoveringMap p) (ψ : C(D, B)) (s : C(D, E))
    (hs : p ∘ s = ψ) {x z : D} (u : Path x z) :
    (hp.monodromy (Path.Homotopic.Quotient.mk (u.map ψ.continuous))
      (⟨s x, congrFun hs x⟩ : p ⁻¹' {ψ x}) : E) = s z := by
  let Γ := s.comp u.toContinuousMap
  have hΓ : p ∘ Γ = u.map ψ.continuous := funext fun t => congrFun hs (u t)
  have hΓ₀ : Γ 0 = s x := congrArg s u.source
  exact (hp.monodromy_eq_apply_one hΓ hΓ₀).trans (congrArg s u.target)

/-- On a compactly placed simply connected chart, continue from the based
sheet to the chart centre and take its unique continuous covering lift. -/
theorem eventually_exists_chart_lift_of_placed_centre_path
    {B : Type*} [TopologicalSpace B] {b : B}
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (a : (n : ℕ) → p n ⁻¹' {ψ n ⟨b, hb n⟩})
    (U : Set B) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : IsCompact (closure U)) (u : U) (c : Path b (u : B)) :
    ∀ᶠ n in atTop, ∃ (hUn : U ⊆ K n) (hcn : ∀ t, c t ∈ K n) (s : C(U, Y n)),
      s u = (hp n).monodromy (Path.Homotopic.Quotient.mk
        (placedPath (hx := hb n) (hy := hUn u.2) (ψ n) c hcn)) (a n) ∧
      ∀ z : U, p n (s z) = ψ n ⟨z, hUn z.2⟩ := by
  filter_upwards [hK (closure U) hU, hK (range c) (isCompact_range c.continuous)] with n hUn hcn
  have hUK : U ⊆ K n := subset_closure.trans hUn
  have hck (t : unitInterval) : c t ∈ K n := hcn (mem_range_self t)
  let ψU : C(U, X n) := (ψ n).comp ⟨inclusion hUK, continuous_inclusion hUK⟩
  let c' := placedPath (hx := hb n) (hy := hUK u.2) (ψ n) c hck
  let a' := (hp n).monodromy (Path.Homotopic.Quotient.mk c') (a n)
  obtain ⟨s, ⟨h₀, hs⟩, -⟩ := (hp n).existsUnique_continuousMap_lifts ψU u a' a'.2
  exact ⟨hUK, hck, s, h₀, congrFun hs⟩

end Thurston
