module

public import Thurston.Levy.PlacedLoopClasses
public import Thurston.Levy.LocalClosedLiftTests
public import Thurston.Topology.MonodromyProjection

@[expose] public section

/-! # Closed-lift subgroups of the limiting pullback chains -/

open Set Filter Function Topology
noncomputable section

namespace Thurston

/-- The actual path lifts on compact pieces of a stable component
stabilise on one subsequence at every level. The limiting closed-lift
subgroups are nested because the covers and chosen points are compatible
with the projections down the pullback chain. -/
theorem exists_stabilising_subsequence_of_placed_coverings
    {J B : Type*} [Preorder J] [Countable J] [TopologicalSpace B] {b : B}
    [Countable (FundamentalGroup B b)] {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : ℕ → J → Type*} [∀ n j, TopologicalSpace (Y n j)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (p : (n : ℕ) → (j : J) → Y n j → X n) (hp : ∀ n j, IsCoveringMap (p n j))
    (e : (n : ℕ) → (j : J) → p n j ⁻¹' {ψ n ⟨b, hb n⟩})
    (P : ∀ n ⦃i j : J⦄, i ≤ j → C(Y n j, Y n i))
    (hP : ∀ n i j (h : i ≤ j), p n i ∘ P n h = p n j)
    (he : ∀ n i j (h : i ≤ j), P n h (e n j : Y n j) = e n i) :
    ∃ (σ : ℕ → ℕ) (H : J → Subgroup (FundamentalGroup B b)), StrictMono σ ∧ Antitone H ∧
      ∀ j g, ∀ᶠ n in atTop,
        ((hp (σ n) j).monodromy (placedLoopClass K ψ hb (σ n) g).toPath (e (σ n) j) =
          e (σ n) j ↔ g ∈ H j) := by
  let F n := placedLoopClass K ψ hb n
  let ρ n j := (hp n j).monodromyPerm (ψ n ⟨b, hb n⟩)
  let closed n j g := ρ n j (F n g) (e n j) = e n j
  change ∃ σ H, StrictMono σ ∧ Antitone H ∧ ∀ j g, ∀ᶠ n in atTop, closed (σ n) j g ↔ g ∈ H j
  apply exists_stabilising_subsequence_of_local_closed_tests closed
  · intro j
    filter_upwards [eventually_placedLoopClass_one K ψ hb hK] with n hn
    show ρ n j (F n 1) (e n j) = e n j
    rw [show F n 1 = 1 from hn, map_one]
    rfl
  · intro j g g'
    filter_upwards [eventually_placedLoopClass_mul K ψ hb hK g g'] with n hn
    intro hg hg'
    change ρ n j (F n g) (e n j) = e n j at hg
    change ρ n j (F n g') (e n j) = e n j at hg'
    show ρ n j (F n (g * g')) (e n j) = e n j
    rw [show F n (g * g') = F n g * F n g' from hn, map_mul, Equiv.Perm.mul_apply, hg', hg]
  · intro j g
    filter_upwards [eventually_placedLoopClass_mul K ψ hb hK g⁻¹ g,
      eventually_placedLoopClass_one K ψ hb hK] with n hmul hone
    intro hg
    change ρ n j (F n g) (e n j) = e n j at hg
    have hv : ρ n j (F n g⁻¹) * ρ n j (F n g) = 1 := by
      rw [← map_mul, ← show F n (g⁻¹ * g) = F n g⁻¹ * F n g from hmul,
        inv_mul_cancel, show F n 1 = 1 from hone, map_one]
    show ρ n j (F n g⁻¹) (e n j) = e n j
    calc
      _ = ρ n j (F n g⁻¹) (ρ n j (F n g) (e n j)) := congrArg _ hg.symm
      _ = (ρ n j (F n g⁻¹) * ρ n j (F n g)) (e n j) := rfl
      _ = _ := by rw [hv]; rfl
  · intro i j hij g
    apply Eventually.of_forall
    intro n hn
    change (hp n j).monodromy (F n g).toPath (e n j) = e n j at hn
    change (hp n i).monodromy (F n g).toPath (e n i) = e n i
    have h := monodromy_projection (hp n i) (hp n j) (P n hij) (hP n i j hij) (F n g).toPath (e n j)
    have hpt : (⟨P n hij (e n j : Y n j), (congrFun (hP n i j hij) (e n j)).trans (e n j).2⟩ :
        p n i ⁻¹' {ψ n ⟨b, hb n⟩}) = e n i := Subtype.ext (he n i j hij)
    rw [hn, hpt, he n i j hij] at h
    exact Subtype.ext h.symm

end Thurston
