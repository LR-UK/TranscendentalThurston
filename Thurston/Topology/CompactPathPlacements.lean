module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # Transporting paths and their homotopies on compact placements -/

open Set Function Topology Filter unitInterval
noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Set X} {x y : X} {hx : x ∈ K} {hy : y ∈ K}

/-- A path contained in the domain of a placement can be transported
without extending the placement outside that domain. -/
def placedPath (ψ : C(K, Y)) (p : Path x y) (hp : ∀ t, p t ∈ K) :
    Path (ψ ⟨x, hx⟩) (ψ ⟨y, hy⟩) where
  toFun t := ψ ⟨p t, hp t⟩
  continuous_toFun := ψ.continuous.comp (p.continuous.subtype_mk _)
  source' := congrArg ψ (Subtype.ext p.source)
  target' := congrArg ψ (Subtype.ext p.target)

theorem placedPath_apply (ψ : C(K, Y)) (p : Path x y) (hp : ∀ t, p t ∈ K) (t : I) :
    placedPath (hx := hx) (hy := hy) ψ p hp t = ψ ⟨p t, hp t⟩ := rfl

/-- A homotopy stays a homotopy under a placement defined on its entire
image. The images of the two boundary paths alone need not suffice. -/
theorem placedPaths_homotopic (ψ : C(K, Y)) {p q : Path x y} {hp : ∀ t, p t ∈ K}
    {hq : ∀ t, q t ∈ K} (F : p.Homotopy q) (hF : ∀ u, F u ∈ K) :
    (placedPath (hx := hx) (hy := hy) ψ p hp).Homotopic (placedPath ψ q hq) := by
  refine ⟨{
    toFun := fun u => ψ ⟨F u, hF u⟩
    continuous_toFun := ψ.continuous.comp (F.continuous.subtype_mk _)
    map_zero_left := fun t => congrArg ψ (Subtype.ext (F.apply_zero t))
    map_one_left := fun t => congrArg ψ (Subtype.ext (F.apply_one t))
    prop' := ?_ }⟩
  intro t u hu
  exact congrArg ψ (Subtype.ext (F.prop' t u hu))

/-- A placement defined eventually on every compact set is eventually
defined on a chosen homotopy and both its boundary paths at once. -/
theorem eventually_placedPaths_homotopic
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] (K : ℕ → Set X)
    (hK : ∀ L : Set X, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, Y n))
    (hx : ∀ n, x ∈ K n) (hy : ∀ n, y ∈ K n)
    {p q : Path x y} (h : p.Homotopic q) :
    ∀ᶠ n in atTop, ∃ (hp : ∀ t, p t ∈ K n) (hq : ∀ t, q t ∈ K n),
      (placedPath (hx := hx n) (hy := hy n) (ψ n) p hp).Homotopic (placedPath (ψ n) q hq) := by
  obtain ⟨F⟩ := h
  filter_upwards [hK (range F) (isCompact_range F.continuous)] with n hn
  have hF (u : I × I) : F u ∈ K n := hn (mem_range_self u)
  exact ⟨fun t => F.apply_zero t ▸ hF (0, t), fun t => F.apply_one t ▸ hF (1, t),
    placedPaths_homotopic (ψ n) F hF⟩

end Thurston
