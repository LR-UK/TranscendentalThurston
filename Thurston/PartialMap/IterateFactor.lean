module

public import Thurston.PartialMap.SurfaceIterateCovering

@[expose] public section

/-! # Splitting the covering of an iterate at an intermediate level -/

open Set Function Topology

noncomputable section

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S] (f : LocalMap S)

/-- The ambient domain of the iterate with a regular endpoint relative to the marks. -/
def regularIterateDomain (A : Set S) (k : ℕ) : Set S :=
  {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∉ A}

/-- The endpoint map in the original marking. -/
def regularIterateMap (A : Set S) (k : ℕ) : f.regularIterateDomain A k → (Aᶜ : Set S) :=
  fun x => ⟨f.totalize^[k] x, x.2.2⟩

/-- A regular iterate domain is contained in the punctured surface. -/
theorem regularIterateDomain_subset_compl {A : Set S}
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (k : ℕ) :
    f.regularIterateDomain A k ⊆ Aᶜ :=
  fun _ hx => f.not_mem_of_totalize_iterate_not_mem hA hx.1 hx.2

/-- The ambient domain and the regular preimage inside the unrestricted iterate domain
differ only by a subtype. -/
def regularIterateDomainEquiv (A : Set S) (k : ℕ) :
    f.regularIterateDomain A k ≃ₜ f.iterateMap k ⁻¹' Aᶜ where
  toFun x := ⟨⟨x, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The regular domain at depth `m+n` is the preimage of the regular domain at depth
`n` inside the domain for the first `m` arrows. -/
def regularIterateSplitEquiv (A : Set S) (m n : ℕ) :
    f.regularIterateDomain A (m + n) ≃ₜ f.iterateMap m ⁻¹' f.regularIterateDomain A n where
  toFun x :=
    let hx := f.mem_iterateDomain_add.1 x.2.1
    ⟨⟨x, hx.1⟩, hx.2, by
      change f.totalize^[n] (f.totalize^[m] x) ∉ A
      rw [← f.totalize_iterate_add]
      exact x.2.2⟩
  invFun x :=
    ⟨x.1, f.mem_iterateDomain_add.2 ⟨x.1.2, x.2.1⟩, by
      rw [f.totalize_iterate_add]
      exact x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The first `m` arrows with a fixed regular endpoint condition at depth `m+n`. -/
def regularIterateStep (A : Set S) (m n : ℕ) :
    f.regularIterateDomain A (m + n) → f.regularIterateDomain A n :=
  (f.regularIterateDomain A n).restrictPreimage (f.iterateMap m) ∘
    f.regularIterateSplitEquiv A m n

@[simp] theorem regularIterateStep_val (A : Set S) (m n : ℕ)
    (x : f.regularIterateDomain A (m + n)) :
    (f.regularIterateStep A m n x : S) = f.totalize^[m] (x : S) := rfl

/-- The split is an exact factorisation of the endpoint covering. -/
theorem regularIterateMap_add (A : Set S) (m n : ℕ) :
    f.regularIterateMap A (m + n) = f.regularIterateMap A n ∘ f.regularIterateStep A m n := by
  funext x
  apply Subtype.ext
  exact f.totalize_iterate_add m n x

/-- The regular domain at depth `m+n` is contained in the regular domain at depth
`m`, because the intermediate point is unmarked. -/
theorem regularIterateDomain_add_subset {A : Set S}
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ) :
    f.regularIterateDomain A (m + n) ⊆ f.regularIterateDomain A m := by
  intro x hx
  have hx₁ := f.mem_iterateDomain_add.1 hx.1
  refine ⟨hx₁.1, f.regularIterateDomain_subset_compl hA n ?_⟩
  refine ⟨hx₁.2, ?_⟩
  rw [← f.totalize_iterate_add]
  exact hx.2

/-- The intermediate lift and the original shorter endpoint agree in the
punctured marking. -/
theorem regularIterateStep_comp_inclusion {A : Set S}
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ) :
    inclusion (f.regularIterateDomain_subset_compl hA n) ∘ f.regularIterateStep A m n =
      f.regularIterateMap A m ∘ inclusion (f.regularIterateDomain_add_subset hA m n) := by
  funext x
  apply Subtype.ext
  rfl

variable [T2Space S] [ChartedSpace ℂ S]

/-- The regular endpoint map is a covering in the original marking. -/
theorem isCoveringMap_regularIterateMap {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (k : ℕ) :
    IsCoveringMap (f.regularIterateMap A k) :=
  (f.isCoveringMap_restrictPreimage_iterateMap_of_finite hAfin hf hsing hA k).comp_homeomorph
    (f.regularIterateDomainEquiv A k)

/-- The first part of the split is also a covering, restricted to the unmarked
intermediate domain. -/
theorem isCoveringMap_regularIterateStep {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ) :
    IsCoveringMap (f.regularIterateStep A m n) := by
  have hcov := f.isCoveringMapOn_iterateMap hf hsing hA
    (fun _ hx => exists_isSimplyConnected_nhds_subset hAfin.isClosed.isOpen_compl hx) m
  exact ((hcov.mono (f.regularIterateDomain_subset_compl hA n)).isCoveringMap_restrictPreimage
    ).comp_homeomorph (f.regularIterateSplitEquiv A m n)

end SurfaceDynamics.LocalMap

