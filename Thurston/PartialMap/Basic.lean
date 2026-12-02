module

public import Thurston.Donor.LocalMap
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Marked partial maps: the unmarked covering and honest partial iteration

This file is the first Thurston module. It works with the donor's
`SurfaceDynamics.LocalMap X`: an open set `f.source ⊆ X` and a map
`f.map : f.source → X`. Iteration is partial, `f.iterate n x : Option X`, and
`none` records that the orbit of `x` left the source before the `n`-th arrow.

A marking of `f` will be a finite set `A ⊆ X` with

* `f.singularValues ⊆ A`, and
* the forward-marking condition `∀ x : f.source, (x : X) ∈ A → f.map x ∈ A`.

The marks need not lie in the source: a marked value may lie outside the open
source, and then the orbit stops there. The lemmas below take only the
hypotheses they use, so `A` is an arbitrary `Set X` and `X` is an arbitrary
topological space. No genus, compactness or finiteness hypothesis appears.
A marked surface with individually labelled marks is later work. These are
statements about the underlying set of marks.

Contents.

1. `isCoveringMap_restrictPreimage_compl_marks`: over the complement of a set
   containing all singular values, `f` restricts to a covering map.
2. One-step lemmas for `f.step`.
3. Composition of partial iterates:
   `f.iterate (m + n) x = (f.iterate m x).bind (f.iterate n)`, together with its
   consequences for defined and undefined iterates.
4. Forward invariance of the marks under defined iterates, and the exit of a
   marked orbit through a marked value outside the source.
5. A concrete check on `ℝ` with a marked orbit that terminates.
-/

open Set

namespace SurfaceDynamics.LocalMap

variable {X : Type*} [TopologicalSpace X]

/-! ### The covering over the complement of the marks -/

/-- If the set `A` contains every singular value of `f`, then `f` is a covering
over the complement of `A`: the restriction `f⁻¹(Aᶜ) → Aᶜ` is a covering map.
This specialises `isCoveringMap_restrictPreimage_regular`. Neither finiteness of
`A` nor the forward-marking condition is needed. -/
theorem isCoveringMap_restrictPreimage_compl_marks (f : LocalMap X) {A : Set X}
    (hA : f.singularValues ⊆ A) :
    IsCoveringMap ((Aᶜ).restrictPreimage f.map) :=
  f.isCoveringMap_restrictPreimage_regular Aᶜ fun y hy => by
    by_contra h
    exact hy (hA h)

/-! ### One step -/

theorem step_of_mem (f : LocalMap X) {x : X} (hx : x ∈ f.source) :
    f.step x = some (f.map ⟨x, hx⟩) := by
  simp [step, hx]

theorem step_of_not_mem (f : LocalMap X) {x : X} (hx : x ∉ f.source) :
    f.step x = none := by
  simp [step, hx]

/-- One step is defined exactly at points of the source, with value `f x`. -/
theorem step_eq_some_iff (f : LocalMap X) {x y : X} :
    f.step x = some y ↔ ∃ hx : x ∈ f.source, f.map ⟨x, hx⟩ = y := by
  constructor
  · intro h
    by_cases hx : x ∈ f.source
    · rw [f.step_of_mem hx] at h
      exact ⟨hx, Option.some.inj h⟩
    · rw [f.step_of_not_mem hx] at h
      cases h
  · rintro ⟨hx, rfl⟩
    exact f.step_of_mem hx

/-! ### Composition of partial iterates -/

/-- The defining recursion: first take one step, then `n` further steps. -/
theorem iterate_succ_eq_bind (f : LocalMap X) (n : ℕ) (x : X) :
    f.iterate (n + 1) x = (f.step x).bind (f.iterate n) := rfl

/-- Outside the source no positive iterate is defined. -/
theorem iterate_succ_of_not_mem (f : LocalMap X) (n : ℕ) {x : X}
    (hx : x ∉ f.source) : f.iterate (n + 1) x = none := by
  rw [iterate_succ_eq_bind, f.step_of_not_mem hx]
  rfl

/-- **Composition of partial iterates.** The `(m + n)`-th iterate is defined at
`x` exactly when the `m`-th iterate is defined at `x` and the `n`-th iterate is
defined at its value. The two values then agree. -/
theorem iterate_add (f : LocalMap X) (m n : ℕ) (x : X) :
    f.iterate (m + n) x = (f.iterate m x).bind (f.iterate n) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n, iterate_succ_eq_bind, iterate_succ_eq_bind,
      Option.bind_assoc]
    congr 1
    funext y
    exact ih y

theorem iterate_one (f : LocalMap X) (x : X) : f.iterate 1 x = f.step x := by
  rw [iterate_succ_eq_bind]
  cases f.step x <;> rfl

/-- The recursion with the last step taken last. -/
theorem iterate_succ' (f : LocalMap X) (n : ℕ) (x : X) :
    f.iterate (n + 1) x = (f.iterate n x).bind f.step := by
  rw [iterate_add]
  congr 1
  funext y
  exact f.iterate_one y

/-- The `(n + 1)`-th iterate is defined with value `z` exactly when the `n`-th
iterate is some `y` in the source and `f y = z`. -/
theorem iterate_succ_eq_some_iff (f : LocalMap X) {n : ℕ} {x z : X} :
    f.iterate (n + 1) x = some z ↔
      ∃ y, f.iterate n x = some y ∧ ∃ hy : y ∈ f.source, f.map ⟨y, hy⟩ = z := by
  rw [iterate_succ', Option.bind_eq_some_iff]
  simp only [step_eq_some_iff]

/-- Composition when the first `m` steps are defined. -/
theorem iterate_add_of_eq_some (f : LocalMap X) {m : ℕ} (n : ℕ) {x y : X}
    (h : f.iterate m x = some y) : f.iterate (m + n) x = f.iterate n y := by
  rw [iterate_add, h]
  rfl

/-- Once an iterate is undefined, every later iterate is undefined. -/
theorem iterate_add_of_eq_none (f : LocalMap X) {m : ℕ} (n : ℕ) {x : X}
    (h : f.iterate m x = none) : f.iterate (m + n) x = none := by
  rw [iterate_add, h]
  rfl

theorem iterate_eq_none_of_le (f : LocalMap X) {m k : ℕ} {x : X}
    (h : f.iterate m x = none) (hmk : m ≤ k) : f.iterate k x = none := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmk
  exact f.iterate_add_of_eq_none n h

/-- **Leaving the source.** If the `m`-th iterate is defined with value outside
the source, then every later iterate is undefined. -/
theorem iterate_eq_none_of_not_mem (f : LocalMap X) {m k : ℕ} {x y : X}
    (h : f.iterate m x = some y) (hy : y ∉ f.source) (hmk : m < k) :
    f.iterate k x = none := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  rw [Nat.add_assoc, f.iterate_add_of_eq_some (n + 1) h, f.iterate_succ_of_not_mem n hy]

/-- Earlier iterates of a defined iterate are defined. A defined `k`-th
iterate passes through the source at each earlier time `m < k`. -/
theorem iterate_mem_source_of_lt (f : LocalMap X) {m k : ℕ} {x z : X}
    (h : f.iterate k x = some z) (hmk : m < k) :
    ∃ y ∈ f.source, f.iterate m x = some y := by
  cases hm : f.iterate m x with
  | none => rw [f.iterate_eq_none_of_le hm hmk.le] at h; cases h
  | some y =>
    refine ⟨y, ?_, rfl⟩
    by_contra hy
    rw [f.iterate_eq_none_of_not_mem hm hy hmk] at h
    cases h

/-! ### Marked orbits -/

/-- **Defined iterates preserve the marks.** If the forward-marking condition
holds for `A`, a point of `A` has every defined iterate in `A`. The same holds
for any forward-invariant set. -/
theorem iterate_mem_of_mem (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A) {n : ℕ} {x y : X}
    (hx : x ∈ A) (h : f.iterate n x = some y) : y ∈ A := by
  induction n generalizing x with
  | zero =>
    rw [iterate_zero] at h
    exact Option.some.inj h ▸ hx
  | succ n ih =>
    by_cases hs : x ∈ f.source
    · rw [f.iterate_succ n x hs] at h
      exact ih (hA ⟨x, hs⟩ hx) h
    · rw [f.iterate_succ_of_not_mem n hs] at h
      cases h

/-- **A marked orbit may terminate.** Suppose the `m`-th iterate of a marked
point is a value `y` outside the open source. Then `y` is marked and every
later iterate is undefined. Under `f.trapped`, by contrast, the whole forward
orbit stays in the source. -/
theorem marked_orbit_exit (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A) {m : ℕ} {x y : X}
    (hx : x ∈ A) (h : f.iterate m x = some y) (hy : y ∉ f.source) :
    y ∈ A ∧ ∀ k, m < k → f.iterate k x = none :=
  ⟨f.iterate_mem_of_mem hA hx h, fun _ hk => f.iterate_eq_none_of_not_mem h hy hk⟩

/-- A marked orbit is either defined forever and stays in the marks and the
source, or it reaches a marked value outside the source at some time `m` and
is undefined from time `m + 1` onwards. -/
theorem marked_orbit_dichotomy (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A) {x : X} (hx : x ∈ A) :
    (∀ n, ∃ y ∈ A ∩ f.source, f.iterate n x = some y) ∨
      ∃ m y, f.iterate m x = some y ∧ y ∈ A ∧ y ∉ f.source ∧
        ∀ k, m < k → f.iterate k x = none := by
  by_cases hall : ∀ n, ∃ y ∈ f.source, f.iterate n x = some y
  · left
    intro n
    obtain ⟨y, hys, hy⟩ := hall n
    exact ⟨y, ⟨f.iterate_mem_of_mem hA hx hy, hys⟩, hy⟩
  · right
    push Not at hall
    classical
    let m := Nat.find (p := fun n => ∀ y ∈ f.source, f.iterate n x ≠ some y) (by
      obtain ⟨n, hn⟩ := hall
      exact ⟨n, hn⟩)
    have hm : ∀ y ∈ f.source, f.iterate m x ≠ some y := Nat.find_spec (p := fun n =>
      ∀ y ∈ f.source, f.iterate n x ≠ some y) _
    -- The `m`-th iterate is defined: for `m = 0` trivially, otherwise because
    -- the `(m - 1)`-th iterate lies in the source.
    have hdef : ∃ y, f.iterate m x = some y := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact ⟨x, by rw [h0]; rfl⟩
      · have hlt : m - 1 < m := Nat.sub_lt hpos Nat.one_pos
        have hmin := Nat.find_min (p := fun n =>
          ∀ y ∈ f.source, f.iterate n x ≠ some y) _ hlt
        push Not at hmin
        obtain ⟨z, hz, hzx⟩ := hmin
        refine ⟨f.map ⟨z, hz⟩, ?_⟩
        have hm1 : m = m - 1 + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hm1, f.iterate_succ_eq_some_iff]
        exact ⟨z, hzx, hz, rfl⟩
    obtain ⟨y, hy⟩ := hdef
    have hys : y ∉ f.source := fun hys => hm y hys hy
    exact ⟨m, y, hy, f.iterate_mem_of_mem hA hx hy, hys,
      fun _ hk => f.iterate_eq_none_of_not_mem hy hys hk⟩

end SurfaceDynamics.LocalMap

/-! ### A terminating marked orbit on the real line

Source `(-∞, 1)`, map `x ↦ x + 1`, marks `{0, 1}`. The forward-marking condition
holds, and the marked point `0` reaches the marked value `1 ∉ source` after one
step. Its second iterate is undefined. This checks that the hypotheses allow
termination of marked orbits. -/

namespace SurfaceDynamics.LocalMap.ExitExample

open Set

/-- The local map `x ↦ x + 1` on the open source `(-∞, 1) ⊆ ℝ`. -/
noncomputable def f : LocalMap ℝ where
  source := ⟨Iio 1, isOpen_Iio⟩
  map x := (x : ℝ) + 1

/-- The marks. -/
def A : Set ℝ := {0, 1}

theorem mem_source_iff (x : ℝ) : x ∈ f.source ↔ x < 1 := Iff.rfl

theorem forward_marked : ∀ x : f.source, (x : ℝ) ∈ A → f.map x ∈ A := by
  rintro ⟨x, hx⟩ hxA
  have hx1 : x < 1 := (mem_source_iff x).1 hx
  rcases hxA with rfl | h1
  · right
    show (0 : ℝ) + 1 = 1
    norm_num
  · have h : x = 1 := h1
    rw [h] at hx1
    exact absurd hx1 (lt_irrefl 1)

theorem iterate_one_zero : f.iterate 1 0 = some 1 := by
  have h0 : (0 : ℝ) ∈ f.source := (mem_source_iff 0).2 one_pos
  rw [f.iterate_succ 0 0 h0, iterate_zero]
  show some ((0 : ℝ) + 1) = some 1
  norm_num

theorem iterate_two_zero : f.iterate 2 0 = none :=
  f.iterate_eq_none_of_not_mem iterate_one_zero
    (fun h => lt_irrefl (1 : ℝ) ((mem_source_iff 1).1 h)) one_lt_two

/-- The marked orbit of `0` exits through the marked value `1`. -/
theorem marked_exit :
    (0 : ℝ) ∈ A ∧ f.iterate 1 0 = some 1 ∧ (1 : ℝ) ∈ A ∧ (1 : ℝ) ∉ f.source ∧
      ∀ k, 1 < k → f.iterate k 0 = none := by
  have h1 : (1 : ℝ) ∉ f.source := fun h => lt_irrefl (1 : ℝ) ((mem_source_iff 1).1 h)
  have hA0 : (0 : ℝ) ∈ A := Or.inl rfl
  obtain ⟨hA1, hnone⟩ := f.marked_orbit_exit forward_marked hA0 iterate_one_zero h1
  exact ⟨hA0, iterate_one_zero, hA1, h1, hnone⟩

end SurfaceDynamics.LocalMap.ExitExample
