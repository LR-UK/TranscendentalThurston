module

public import Thurston.Levy.PlacedChartSheets
public import Thurston.Levy.LiftedStableChartTransition

@[expose] public section

/-! # Coefficient changes for overlapping stabilized covering sheets -/

open Set Filter Function Metric Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- Two sections over the same placed path stay equal if their initial
lifted values agree. -/
theorem placed_sections_eq_along_path
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} (hp : IsCoveringMap p)
    {K U V : Set B} (ψ : C(K, X)) (hu : U ⊆ K) (hv : V ⊆ K)
    (s : C(U, Y)) (t : C(V, Y))
    (hs : ∀ z : U, p (s z) = ψ ⟨z, hu z.2⟩)
    (ht : ∀ z : V, p (t z) = ψ ⟨z, hv z.2⟩)
    {O : Set B} (hOU : O ⊆ U) (hOV : O ⊆ V)
    {x z : O} (c : Path x z)
    (he : s ⟨x, hOU x.2⟩ = t ⟨x, hOV x.2⟩) :
    s ⟨z, hOU z.2⟩ = t ⟨z, hOV z.2⟩ := by
  let jU : C(O, U) := ⟨inclusion hOU, continuous_inclusion hOU⟩
  let jV : C(O, V) := ⟨inclusion hOV, continuous_inclusion hOV⟩
  let jK : C(O, K) := ⟨inclusion (hOU.trans hu), continuous_inclusion (hOU.trans hu)⟩
  have hS : p ∘ (s.comp jU) = ψ.comp jK := funext fun v => hs (jU v)
  have hT : p ∘ (t.comp jV) = ψ.comp jK := funext fun v => ht (jV v)
  have h := monodromy_image_path_through_section hp (ψ.comp jK) (s.comp jU) hS c
  have h' := monodromy_image_path_through_section hp (ψ.comp jK) (t.comp jV) hT c
  have h₀ : (⟨(s.comp jU) x, congrFun hS x⟩ : p ⁻¹' {ψ.comp jK x}) =
      (⟨(t.comp jV) x, congrFun hT x⟩ : p ⁻¹' {ψ.comp jK x}) := Subtype.ext he
  rw [h₀] at h
  exact h.symm.trans h'

/-- The exact moving-coordinate transition carries a quadratic
coefficient whenever the fixed overlap test identifies the two
placed covering sections. -/
theorem coefficient_change_of_placed_sections
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {p : Y → X} (hp : IsCoveringMap p) {K U V : Set B}
    (ψ : C(K, X)) (hu : U ⊆ K) (hv : V ⊆ K)
    (s : C(U, Y)) (t : C(V, Y))
    (hs : ∀ z : U, p (s z) = ψ ⟨z, hu z.2⟩)
    (ht : ∀ z : V, p (t z) = ψ ⟨z, hv z.2⟩)
    {O : Set B} (hOU : O ⊆ U) (hOV : O ⊆ V)
    {x z : O} (c : Path x z)
    (he : s ⟨x, hOU x.2⟩ = t ⟨x, hOV x.2⟩)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {C D : ℂ → Y} {τ : ℂ → ℂ} {w : ℂ}
    (hC : ContinuousAt C w) (hD : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) D (τ w))
    (hτ : DifferentiableAt ℂ τ w)
    (hπ : p ∘ C =ᶠ[𝓝 w] p ∘ D ∘ τ)
    (hCs : C w = s ⟨z, hOU z.2⟩) (hDt : D (τ w) = t ⟨z, hOV z.2⟩) :
    pbQD q C w w = pbQD q D (τ w) (τ w) * deriv τ w ^ 2 := by
  have hEq : C w = D (τ w) :=
    hCs.trans ((placed_sections_eq_along_path hp ψ hu hv s t hs ht hOU hOV c he).trans hDt.symm)
  obtain ⟨J, hJ, hπJ⟩ := hp.isLocalHomeomorph (C w)
  have hInj : ∃ U ∈ 𝓝 (C w), InjOn p U :=
    ⟨J.source, J.open_source.mem_nhds hJ, hπJ ▸ J.injOn⟩
  exact lifted_stable_chart_coefficient_change hq hτ hD hC hEq hπ hInj

end Thurston
