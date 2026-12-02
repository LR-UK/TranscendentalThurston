module

public import Thurston.PartialMap.Basic

@[expose] public section

/-! # Domains of the partial iterates

For a local map `f` with open source `W` the domain of the `j`-th iterate is

  `D_j = {x | f.iterate j x = some y for some y}`.

Thus `D₀` is the whole space and `D₁ = W`. For `j > 0` the first `j` inputs
`x, f x, …, f^{j-1} x` lie in `W`; the endpoint `f^j x` may lie outside `W`.

On `D_j` the endpoint is the value of the total map `f.totalize^[j]`, where
`f.totalize` extends `f` by the identity outside `W`
(`iterate_eq_some_totalize`). Values of `f.totalize` outside `W` never enter
a statement about `D_j`. Composition of endpoints is then just
`Function.iterate_add`. With continuity of `f.map`, every `D_j` is open and the
endpoint map is continuous on it.
-/

open Set Function Topology

namespace SurfaceDynamics.LocalMap

variable {X : Type*} [TopologicalSpace X]

/-- The domain `D_j` of the `j`-th partial iterate: the points at which the
first `j` steps are all defined. The endpoint may lie outside the source. -/
def iterateDomain (f : LocalMap X) (j : ℕ) : Set X :=
  {x | ∃ y, f.iterate j x = some y}

@[simp] theorem iterateDomain_zero (f : LocalMap X) : f.iterateDomain 0 = univ := by
  ext x
  simp [iterateDomain]

theorem iterateDomain_one (f : LocalMap X) : f.iterateDomain 1 = (f.source : Set X) := by
  ext x
  simp only [iterateDomain, mem_ofPred_eq, iterate_one, step_eq_some_iff]
  constructor
  · rintro ⟨_, hx, -⟩
    exact hx
  · intro hx
    exact ⟨_, hx, rfl⟩

/-- On `D_j` the partial iterate is the iterate of the totalised map. -/
theorem iterate_eq_some_totalize (f : LocalMap X) {j : ℕ} {x : X}
    (hx : x ∈ f.iterateDomain j) : f.iterate j x = some (f.totalize^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    obtain ⟨z, hz⟩ := hx
    have hxs : x ∈ f.source := by
      by_contra h
      rw [f.iterate_succ_of_not_mem j h] at hz
      cases hz
    rw [f.iterate_succ j x hxs] at hz ⊢
    rw [ih ⟨z, hz⟩, Function.iterate_succ_apply, f.totalize_eq hxs]

/-- A defined iterate is the iterate of the totalised map on `D_j`. -/
theorem iterate_eq_some_iff (f : LocalMap X) {j : ℕ} {x y : X} :
    f.iterate j x = some y ↔ x ∈ f.iterateDomain j ∧ f.totalize^[j] x = y := by
  constructor
  · intro h
    exact ⟨⟨y, h⟩, Option.some.inj ((f.iterate_eq_some_totalize ⟨y, h⟩).symm.trans h)⟩
  · rintro ⟨hx, rfl⟩
    exact f.iterate_eq_some_totalize hx

/-- Outside `D_j` the partial iterate is undefined. -/
theorem iterate_eq_none_iff (f : LocalMap X) {j : ℕ} {x : X} :
    f.iterate j x = none ↔ x ∉ f.iterateDomain j := by
  constructor
  · rintro h ⟨y, hy⟩
    rw [h] at hy
    cases hy
  · intro h
    cases hj : f.iterate j x with
    | none => rfl
    | some y => exact absurd ⟨y, hj⟩ h

/-- **Domains of composites.** `D_{m+n}` consists of the points of `D_m` whose
`m`-th endpoint lies in `D_n`. -/
theorem mem_iterateDomain_add (f : LocalMap X) {m n : ℕ} {x : X} :
    x ∈ f.iterateDomain (m + n) ↔
      x ∈ f.iterateDomain m ∧ f.totalize^[m] x ∈ f.iterateDomain n := by
  constructor
  · rintro ⟨z, hz⟩
    rw [iterate_add] at hz
    cases hm : f.iterate m x with
    | none =>
      rw [hm] at hz
      cases hz
    | some y =>
      rw [hm, Option.bind_some] at hz
      obtain ⟨hxm, rfl⟩ := f.iterate_eq_some_iff.1 hm
      exact ⟨hxm, z, hz⟩
  · rintro ⟨hxm, z, hz⟩
    exact ⟨z, by rw [f.iterate_add_of_eq_some n (f.iterate_eq_some_totalize hxm)]; exact hz⟩

/-- **Endpoints of composites.** On `D_{m+n}` the endpoint is the `n`-th endpoint
of the `m`-th endpoint. -/
theorem totalize_iterate_add (f : LocalMap X) (m n : ℕ) (x : X) :
    f.totalize^[m + n] x = f.totalize^[n] (f.totalize^[m] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- `D_{j+1}` consists of the points of the source whose image lies in `D_j`. -/
theorem iterateDomain_succ (f : LocalMap X) (j : ℕ) :
    f.iterateDomain (j + 1) = (f.source : Set X) ∩ f.totalize ⁻¹' f.iterateDomain j := by
  ext x
  rw [Nat.add_comm, mem_iterateDomain_add, iterateDomain_one]
  rfl

theorem mem_iterateDomain_succ (f : LocalMap X) {j : ℕ} {x : X} :
    x ∈ f.iterateDomain (j + 1) ↔ x ∈ f.source ∧ f.totalize x ∈ f.iterateDomain j := by
  rw [iterateDomain_succ]
  rfl

/-- The domains decrease. -/
theorem iterateDomain_succ_subset (f : LocalMap X) (j : ℕ) :
    f.iterateDomain (j + 1) ⊆ f.iterateDomain j := fun _ hx =>
  (f.mem_iterateDomain_add.1 hx).1

theorem iterateDomain_antitone (f : LocalMap X) : Antitone f.iterateDomain :=
  antitone_nat_of_succ_le f.iterateDomain_succ_subset

/-- The endpoint of a point of `D_{j+1}` after `j` steps lies in the source. -/
theorem totalize_iterate_mem_source (f : LocalMap X) {j : ℕ} {x : X}
    (hx : x ∈ f.iterateDomain (j + 1)) : f.totalize^[j] x ∈ f.source := by
  have h := (f.mem_iterateDomain_add (m := j) (n := 1)).1 hx
  rw [iterateDomain_one] at h
  exact h.2

/-- A point of `D_j` whose endpoint is unmarked is itself unmarked, when the
marks are forward invariant. -/
theorem not_mem_of_totalize_iterate_not_mem (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A) {j : ℕ} {x : X}
    (hx : x ∈ f.iterateDomain j) (hy : f.totalize^[j] x ∉ A) : x ∉ A := fun hxA =>
  hy (f.iterate_mem_of_mem hA hxA (f.iterate_eq_some_totalize hx))

/-! ### Openness and continuity -/

/-- With a continuous one-step map, every `D_j` is open. -/
theorem isOpen_iterateDomain (f : LocalMap X) (hf : Continuous f.map) (j : ℕ) :
    IsOpen (f.iterateDomain j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterateDomain_succ]
    exact (f.continuousOn_totalize hf).isOpen_inter_preimage f.source.isOpen ih

/-- With a continuous one-step map, the endpoint is continuous on `D_j`. -/
theorem continuousOn_totalize_iterate (f : LocalMap X) (hf : Continuous f.map) (j : ℕ) :
    ContinuousOn (f.totalize^[j]) (f.iterateDomain j) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    rw [Function.iterate_succ]
    refine ih.comp ((f.continuousOn_totalize hf).mono fun x hx => ?_) fun x hx => ?_
    · exact (f.mem_iterateDomain_succ.1 hx).1
    · exact (f.mem_iterateDomain_succ.1 hx).2

/-- The endpoint map `D_j → X`, `x ↦ f^j x`. -/
noncomputable def iterateMap (f : LocalMap X) (j : ℕ) : f.iterateDomain j → X :=
  fun x => f.totalize^[j] x

theorem iterateMap_apply (f : LocalMap X) (j : ℕ) (x : f.iterateDomain j) :
    f.iterateMap j x = f.totalize^[j] x := rfl

theorem iterate_eq_some_iterateMap (f : LocalMap X) (j : ℕ) (x : f.iterateDomain j) :
    f.iterate j x = some (f.iterateMap j x) :=
  f.iterate_eq_some_totalize x.2

theorem continuous_iterateMap (f : LocalMap X) (hf : Continuous f.map) (j : ℕ) :
    Continuous (f.iterateMap j) :=
  continuousOn_iff_continuous_domRestrict.1 (f.continuousOn_totalize_iterate hf j)

end SurfaceDynamics.LocalMap

namespace SurfaceDynamics.LocalMap.ExitExample

/-- In the terminating example, `0 ∈ D₁` and `0 ∉ D₂`. -/
theorem zero_mem_iterateDomain_one_not_two :
    (0 : ℝ) ∈ f.iterateDomain 1 ∧ (0 : ℝ) ∉ f.iterateDomain 2 :=
  ⟨⟨1, iterate_one_zero⟩, f.iterate_eq_none_iff.1 iterate_two_zero⟩

end SurfaceDynamics.LocalMap.ExitExample
