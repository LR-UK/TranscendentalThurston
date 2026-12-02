module

public import Thurston.Donor.LocalMap

@[expose] public section

/-! # The post-singular marking of a local map -/

open Set

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S]

/-- The post-singular set is the union of all defined forward images
of the singular values, including time zero. -/
def postsingularSet (f : LocalMap S) : Set S :=
  {y | ∃ x ∈ f.singularValues, ∃ n, f.iterate n x = some y}

/-- Time zero puts every singular value in the post-singular set. -/
theorem singularValues_subset_postsingularSet (f : LocalMap S) :
    f.singularValues ⊆ f.postsingularSet :=
  fun x hx => ⟨x, hx, 0, f.iterate_zero x⟩

/-- A defined orbit can be extended by one further step if its last
point belongs to the domain. -/
theorem iterate_succ_eq_some_of_last_mem_source (f : LocalMap S)
    {n : ℕ} {x y : S} (hxy : f.iterate n x = some y) (hy : y ∈ f.source) :
    f.iterate (n + 1) x = some (f.map ⟨y, hy⟩) := by
  induction n generalizing x with
  | zero =>
      have hx : x = y := Option.some.inj hxy
      subst x
      simp [f.iterate_succ 0 y hy]
  | succ n ih =>
      by_cases hx : x ∈ f.source
      · rw [f.iterate_succ n x hx] at hxy
        rw [f.iterate_succ (n + 1) x hx]
        exact ih hxy
      · simp [LocalMap.iterate, LocalMap.step, hx] at hxy

/-- The post-singular set is forward invariant wherever the map is
defined, including when a later iterate leaves the domain. -/
theorem map_mem_postsingularSet (f : LocalMap S) (y : f.source)
    (hy : (y : S) ∈ f.postsingularSet) : f.map y ∈ f.postsingularSet := by
  obtain ⟨x, hx, n, hn⟩ := hy
  exact ⟨x, hx, n + 1, f.iterate_succ_eq_some_of_last_mem_source hn y.2⟩

/-- The post-singular set is the smallest set containing the singular
values and forward invariant on the domain. -/
theorem postsingularSet_subset_of_forward (f : LocalMap S) {A : Set S}
    (hA : f.singularValues ⊆ A)
    (hforward : ∀ y : f.source, (y : S) ∈ A → f.map y ∈ A) :
    f.postsingularSet ⊆ A := by
  rintro y ⟨x, hx, n, hn⟩
  have hstart : x ∈ A := hA hx
  clear hx
  induction n generalizing x with
  | zero =>
      have h : x = y := Option.some.inj hn
      exact h ▸ hstart
  | succ n ih =>
      by_cases hx : x ∈ f.source
      · rw [f.iterate_succ n x hx] at hn
        exact ih _ hn (hforward ⟨x, hx⟩ hstart)
      · simp [LocalMap.iterate, LocalMap.step, hx] at hn

end SurfaceDynamics.LocalMap
