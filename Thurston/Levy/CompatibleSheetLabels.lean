module

public import Thurston.Levy.FiniteSheetLabels

@[expose] public section

/-! # Compatible placements of named sheets at all finite pullback levels -/

open Set Function Filter

noncomputable section

namespace Thurston

variable {G I : Type*} [Group G]

/-- The quotient labels reached by a fixed finite set of loop names. -/
def namedSheetSet (K : Subgroup G) (labels : I → G) : Set (G ⧸ K) :=
  range fun i => QuotientGroup.mk (labels i)

/-- Forgetting sheets from a smaller subgroup to a larger one preserves the
names of all sheets that were selected for the compact pieces. -/
def namedSheetProjection {K L : Subgroup G} (h : K ≤ L) (labels : I → G)
    (x : namedSheetSet K labels) : namedSheetSet L labels :=
  ⟨QuotientGroup.mk (labels x.2.choose), mem_range_self x.2.choose⟩

/-- The projection of a sheet named by a loop keeps the same name. -/
theorem namedSheetProjection_mk {K L : Subgroup G} (h : K ≤ L) (labels : I → G) (i : I) :
    namedSheetProjection h labels ⟨QuotientGroup.mk (labels i), mem_range_self i⟩ =
      ⟨QuotientGroup.mk (labels i), mem_range_self i⟩ := by
  let a : namedSheetSet K labels := ⟨QuotientGroup.mk (labels i), mem_range_self i⟩
  change namedSheetProjection h labels a = _
  apply Subtype.ext
  exact QuotientGroup.eq.2 (h (QuotientGroup.eq.1 a.2.choose_spec))

/-- On a fixed finite collection of levels, the eventual finite-sheet
placements commute with all actual projections which preserve monodromy
and the marked point. The conclusion holds on the entire selected quotient
ranges, including labels that name the same sheet. -/
theorem eventually_exists_compatible_namedSheet_embeddings
    {J : Type*} [Preorder J] [Finite J] [Finite I] {X : ℕ → J → Type*}
    (ρ : (n : ℕ) → (j : J) → G →* Equiv.Perm (X n j))
    (a : (n : ℕ) → (j : J) → X n j) (K : J → Subgroup G) (hK : Antitone K)
    (hstab : ∀ j g, ∀ᶠ n in atTop, g ∈ monodromyStabilizer (ρ n j) (a n j) ↔ g ∈ K j)
    (π : ∀ n {i j : J}, i ≤ j → X n j → X n i)
    (ha : ∀ n {i j : J} (h : i ≤ j), π n h (a n j) = a n i)
    (hπ : ∀ n {i j : J} (h : i ≤ j) (g : G) (x : X n j),
      π n h (ρ n j g x) = ρ n i g (π n h x))
    (labels : I → G) :
    ∀ᶠ n in atTop, ∃ E : (j : J) → namedSheetSet (K j) labels ↪ X n j,
      (∀ j i, E j ⟨QuotientGroup.mk (labels i), mem_range_self i⟩ = ρ n j (labels i) (a n j)) ∧
      (∀ {i j : J} (h : i ≤ j) x, π n h (E j x) = E i (namedSheetProjection (hK h) labels x)) := by
  classical
  have he : ∀ᶠ n in atTop, ∀ j, ∃ F : namedSheetSet (K j) labels ↪ X n j,
      ∀ i, F ⟨QuotientGroup.mk (labels i), mem_range_self i⟩ = ρ n j (labels i) (a n j) := by
    rw [Filter.eventually_all]
    exact fun j => eventually_exists_embedding_of_finite_sheet_labels (fun n => ρ n j)
      (fun n => a n j) (K j) (hstab j) labels
  filter_upwards [he] with n hn
  choose E hE using hn
  refine ⟨E, hE, ?_⟩
  rintro i j hij ⟨z, w, rfl⟩
  rw [hE j w, hπ, ha, namedSheetProjection_mk, hE i w]

end Thurston
