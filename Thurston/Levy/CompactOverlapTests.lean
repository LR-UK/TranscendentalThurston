module

public import Thurston.Levy.PlacedSectionOverlap
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-! # Uniform stabilization of sheet tests on compact overlaps -/

open Set Filter Function Topology
noncomputable section
namespace Thurston

/-- Pointwise stabilized overlap tests are uniform on a compact
overlap. Agreement and disagreement of sections both persist
through each path-connected comparison neighbourhood. -/
theorem eventually_all_compact_placed_overlap_tests
    {B Z : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [TopologicalSpace Z]
    {q : Z → B} (hq : IsCoveringMap q)
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    {p : (n : ℕ) → Y n → X n} (hp : ∀ n, IsCoveringMap (p n))
    (K : ℕ → Set B) (ψ : (n : ℕ) → C(K n, X n))
    {U V L : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hL : IsCompact L) (hLU : L ⊆ U) (hLV : L ⊆ V)
    (S : C(U, Z)) (T : C(V, Z))
    (hS : ∀ z : U, q (S z) = z) (hT : ∀ z : V, q (T z) = z)
    (s : (n : ℕ) → C(U, Y n)) (t : (n : ℕ) → C(V, Y n))
    (hSn : ∀ᶠ n in atTop, ∃ hu : U ⊆ K n, ∀ z : U, p n (s n z) = ψ n ⟨z, hu z.2⟩)
    (hTn : ∀ᶠ n in atTop, ∃ hv : V ⊆ K n, ∀ z : V, p n (t n z) = ψ n ⟨z, hv z.2⟩)
    (hTest : ∀ x (hxU : x ∈ U) (hxV : x ∈ V), ∀ᶠ n in atTop,
      s n ⟨x, hxU⟩ = t n ⟨x, hxV⟩ ↔ S ⟨x, hxU⟩ = T ⟨x, hxV⟩) :
    ∀ᶠ n in atTop, ∀ x (hx : x ∈ L), s n ⟨x, hLU hx⟩ = t n ⟨x, hLV hx⟩ ↔
      S ⟨x, hLU hx⟩ = T ⟨x, hLV hx⟩ := by
  classical
  have hOpen (x : L) := (isOpen_isPathConnected_basis (x : B)).mem_iff.1
    ((hU.inter hV).mem_nhds ⟨hLU x.2, hLV x.2⟩)
  choose O hO hSub using hOpen
  have hcover : L ⊆ ⋃ x, O x := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hO ⟨x, hx⟩).2.1⟩
  obtain ⟨l, hl⟩ := hL.elim_finite_subcover O (fun i => (hO i).1) hcover
  filter_upwards [hSn, hTn,
    Filter.eventually_all.2 (fun i : l => hTest i.val (hLU i.val.2) (hLV i.val.2))]
    with n ⟨hu, hs⟩ ⟨hv, ht⟩ hn
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hl hx)
  let : PathConnectedSpace (O i) := isPathConnected_iff_pathConnectedSpace.mp (hO i).2.2
  have hOU : O i ⊆ U := (hSub i).trans inter_subset_left
  have hOV : O i ⊆ V := (hSub i).trans inter_subset_right
  let c : Path (⟨(i : B), (hO i).2.1⟩ : O i) ⟨x, hxi⟩ := PathConnectedSpace.somePath _ _
  have hActual : s n ⟨x, hLU hx⟩ = t n ⟨x, hLV hx⟩ ↔
      s n ⟨i, hLU i.2⟩ = t n ⟨i, hLV i.2⟩ :=
    ⟨placed_sections_eq_along_path (hp n) (ψ n) hu hv (s n) (t n) hs ht hOU hOV c.symm,
      placed_sections_eq_along_path (hp n) (ψ n) hu hv (s n) (t n) hs ht hOU hOV c⟩
  let I : C((univ : Set B), B) := ContinuousMap.subtypeVal _
  have hRef : S ⟨i, hLU i.2⟩ = T ⟨i, hLV i.2⟩ ↔ S ⟨x, hLU hx⟩ = T ⟨x, hLV hx⟩ :=
    ⟨placed_sections_eq_along_path hq I (subset_univ _) (subset_univ _) S T hS hT hOU hOV c,
      placed_sections_eq_along_path hq I (subset_univ _) (subset_univ _) S T hS hT hOU hOV c.symm⟩
  exact hActual.trans ((hn ⟨i, hi⟩).trans hRef)

end Thurston
