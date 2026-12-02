module

public import Thurston.PartialMap.IterateFactor

@[expose] public section

/-! # The actual compatible tower of regular iterates -/

open Set Function Topology

noncomputable section

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S] (f : LocalMap S) (A : Set S)

/-- Project from a deeper regular iterate to an earlier one by
taking precisely the intervening arrows. -/
def regularIterateBetween {i j : ℕ} (h : i ≤ j) :
    f.regularIterateDomain A j → f.regularIterateDomain A i :=
  f.regularIterateStep A (j - i) i ∘ inclusion (by rw [Nat.sub_add_cancel h])

@[simp]
theorem regularIterateBetween_val {i j : ℕ} (h : i ≤ j) (x : f.regularIterateDomain A j) :
    (f.regularIterateBetween A h x : S) = f.totalize^[j - i] (x : S) := rfl

/-- The endpoint on the original surface is unchanged by projecting
through any intermediate level. -/
theorem regularIterateMap_between {i j : ℕ} (h : i ≤ j) :
    f.regularIterateMap A i ∘ f.regularIterateBetween A h = f.regularIterateMap A j := by
  funext x
  apply Subtype.ext
  change f.totalize^[i] ((f.regularIterateBetween A h x : S)) = f.totalize^[j] x
  rw [f.regularIterateBetween_val A, ← f.totalize_iterate_add, Nat.sub_add_cancel h]

/-- These are the actual intermediate maps of one tower. -/
theorem regularIterateBetween_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    f.regularIterateBetween A hij ∘ f.regularIterateBetween A hjk =
      f.regularIterateBetween A (hij.trans hjk) := by
  funext x
  apply Subtype.ext
  change (f.regularIterateBetween A hij (f.regularIterateBetween A hjk x) : S) =
    (f.regularIterateBetween A (hij.trans hjk) x : S)
  rw [f.regularIterateBetween_val A, f.regularIterateBetween_val A,
    f.regularIterateBetween_val A, ← f.totalize_iterate_add]
  have h : k - j + (j - i) = k - i := by omega
  rw [h]

variable [T2Space S] [ChartedSpace ℂ S]

/-- The map between any two levels remains a covering. -/
theorem isCoveringMap_regularIterateBetween (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) {i j : ℕ} (h : i ≤ j) :
    IsCoveringMap (f.regularIterateBetween A h) := by
  let e : f.regularIterateDomain A j ≃ₜ f.regularIterateDomain A ((j - i) + i) :=
    Homeomorph.setCongr (by rw [Nat.sub_add_cancel h])
  have he : f.regularIterateBetween A h = f.regularIterateStep A (j - i) i ∘ e := rfl
  rw [he]
  exact (f.isCoveringMap_regularIterateStep hAfin hf hsing hA (j - i) i).comp_homeomorph e

end SurfaceDynamics.LocalMap
