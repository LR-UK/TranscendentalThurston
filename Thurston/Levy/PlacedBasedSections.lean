module

public import Thurston.Levy.BasedChartOverlap

@[expose] public section

/-! # Based chart sections chosen consistently using the closed-lift tests -/

open Set Filter Function Topology
noncomputable section
namespace Thurston

/-- The centre of a local section names a sheet in the actual cover by
lifting the corresponding placed centre path. -/
def IsPlacedBasedSection
    {B : Type*} [TopologicalSpace B] {b : B}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K U : Set B} (ψ : C(K, X)) (hb : b ∈ K)
    {p : Y → X} (hp : IsCoveringMap p) (e : p ⁻¹' {ψ ⟨b, hb⟩})
    (x : U) (c : Path b (x : B)) (s : C(U, Y)) : Prop :=
  ∃ (hu : U ⊆ K) (hc : ∀ τ, c τ ∈ K),
    (∀ w : U, p (s w) = ψ ⟨w, hu w.2⟩) ∧
    s x = (hp.monodromy (Path.Homotopic.Quotient.mk
      (placedPath (hx := hb) (hy := hu x.2) ψ c hc)) e : Y)

/-- Compact placements along an exhaustion give a sequence of based
sections on every relatively compact simply connected chart. -/
theorem exists_eventually_placedBasedSection
    {B : Type*} [TopologicalSpace B] {b : B}
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {ψ n ⟨b, hb n⟩})
    (U : Set B) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : IsCompact (closure U)) (x : U) (c : Path b (x : B)) :
    ∃ s : (n : ℕ) → C(U, Y n),
      ∀ᶠ n in atTop, IsPlacedBasedSection (ψ n) (hb n) (hp n) (e n) x c (s n) := by
  classical
  have h : ∀ᶠ n in atTop, ∃ s, IsPlacedBasedSection (ψ n) (hb n) (hp n) (e n) x c s := by
    filter_upwards [eventually_exists_chart_lift_of_placed_centre_path K hK ψ hb p hp e U hU x c]
      with n hn
    obtain ⟨hu, hc, s, h₀, hs⟩ := hn
    exact ⟨s, hu, hc, hs, h₀⟩
  let s (n : ℕ) : C(U, Y n) :=
    if h : ∃ s, IsPlacedBasedSection (ψ n) (hb n) (hp n) (e n) x c s then
      Classical.choose h else ContinuousMap.const _ (e n)
  refine ⟨s, ?_⟩
  filter_upwards [h] with n hn
  simpa only [s, dite_eq_left hn] using Classical.choose_spec hn

/-- Projecting a path to the centre of the limiting sheet supplies
the required based path. -/
theorem monodromy_projected_cover_path
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} (hp : IsCoveringMap p) {x y : E} (c : Path x y) :
    (hp.monodromy (Path.Homotopic.Quotient.mk (c.map hp.continuous))
      (⟨x, rfl⟩ : p ⁻¹' {p x}) : E) = y := by
  exact monodromy_image_path_through_section hp ⟨p, hp.continuous⟩
    (ContinuousMap.id E) rfl c

/-- Fixed overlap points distinguish the actual placed sheets exactly
when they distinguish the limiting sections. -/
theorem eventually_placedBasedSections_overlap_iff
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] {q : E → B} (hq : IsCoveringMap q)
    {b : B} (a : q ⁻¹' {b})
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {ψ n ⟨b, hb n⟩})
    (hstab : ∀ g : FundamentalGroup B b, ∀ᶠ n in atTop,
      (hp n).monodromy (placedLoopClass K ψ hb n g).toPath (e n) = e n ↔
        hq.monodromy g.toPath a = a)
    {U V : Set B} [PathConnectedSpace U] [PathConnectedSpace V]
    (x : U) (y : V) (c : Path b (x : B)) (d : Path b (y : B))
    (S : C(U, E)) (T : C(V, E))
    (hS : ∀ w : U, q (S w) = w) (hT : ∀ w : V, q (T w) = w)
    (hSc : S x = (hq.monodromy (Path.Homotopic.Quotient.mk c) a : E))
    (hTc : T y = (hq.monodromy (Path.Homotopic.Quotient.mk d) a : E))
    (s : (n : ℕ) → C(U, Y n)) (t : (n : ℕ) → C(V, Y n))
    (hs : ∀ᶠ n in atTop, IsPlacedBasedSection (ψ n) (hb n) (hp n) (e n) x c (s n))
    (ht : ∀ᶠ n in atTop, IsPlacedBasedSection (ψ n) (hb n) (hp n) (e n) y d (t n))
    {z : B} (hzU : z ∈ U) (hzV : z ∈ V) :
    ∀ᶠ n in atTop, s n ⟨z, hzU⟩ = t n ⟨z, hzV⟩ ↔ S ⟨z, hzU⟩ = T ⟨z, hzV⟩ := by
  let u : Path x (⟨z, hzU⟩ : U) := PathConnectedSpace.somePath _ _
  let v : Path y (⟨z, hzV⟩ : V) := PathConnectedSpace.somePath _ _
  apply eventually_based_chart_overlap_eq hq a K hK ψ hb p hp e hzU hzV x y c d u v
    S T hS hT hSc hTc s t hs ht
  exact hstab (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((c.trans (u.map continuous_subtype_val)).trans (d.trans (v.map continuous_subtype_val)).symm)))

end Thurston
