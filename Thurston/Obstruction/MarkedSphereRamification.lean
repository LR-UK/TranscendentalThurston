module

public import Thurston.Obstruction.MarkedLocalDegree
public import Thurston.Obstruction.SphereUnramifiedPreimages

@[expose] public section

/-! # The four-mark count for a branched cover with independent sphere coordinates -/

open Set Function Finset TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

namespace Thurston

private theorem mem_image_symm_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq X] [DecidableEq Y] (β : X ≃ₜ Y) (D : Finset Y) (x : X) :
    x ∈ D.image β.symm ↔ β x ∈ D := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simpa only [β.apply_symm_apply] using hy
  · intro hx
    exact Finset.mem_image.2 ⟨β x, hx, β.symm_apply_apply x⟩

/-- Use a holomorphic sphere representative to obtain the fibre and
ramification counts in the original topological marking. Source and
target coordinates may differ, so the postcritical condition is
computed using the original map and its topological local degrees. -/
theorem exists_unramified_preimage_outside_marks_of_four_of_sphere_model
    {S : Type*} [TopologicalSpace S] (f : S → S) (e : S → ℕ)
    (hlocal : ∀ x, IsLocalPowerAt f x (e x))
    (α β : S ≃ₜ OnePoint ℂ) (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hEq : ∀ x, g (β x) = α (f x))
    (A : Finset S) (hd : 2 ≤ degree g) (hforward : ∀ x ∈ A, f x ∈ A)
    (hbranch : ∀ x, 1 < e x → f x ∈ A) (hex : ¬ HasOrbifoldSignature2222 f e) :
    ∃ m : ℕ, 0 < m ∧ ∀ I : Finset S, I ⊆ A → I.card = 4 →
      ∃ a ∈ I, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x := by
  classical
  have he (x : S) : localMultiplicity g (β x) = e x :=
    localMultiplicity_eq_of_marked_localPower α β g hEq (hlocal x)
  have he' (y : OnePoint ℂ) : e (β.symm y) = localMultiplicity g y := by
    simpa only [β.apply_symm_apply] using (he (β.symm y)).symm
  have hpos (x : S) : 1 ≤ e x := Nat.pos_of_ne_zero (hlocal x).ne_zero
  have hA (x : S) (hx : f x ∉ A) : x ∉ A ∧ e x = 1 :=
    ⟨fun h => hx (hforward x h),
      le_antisymm (Nat.le_of_not_gt (fun hg => hx (hbranch x hg))) (hpos x)⟩
  have hf : Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := g.surjective (α y)
    refine ⟨β.symm z, α.injective ?_⟩
    rw [← hEq, β.apply_symm_apply, hz]
  let C' := g.finite_setOf_one_lt_localMultiplicity.toFinset
  let C := C'.image β.symm
  have hC (x : S) : x ∈ C ↔ 1 < e x := by
    rw [mem_image_symm_iff, ← he]
    exact Set.Finite.mem_toFinset _
  have hfibre (B : Finset S) : ∃ D : Finset S,
      (∀ x, x ∈ D ↔ f x ∈ B) ∧ (∑ x ∈ D, e x) = degree g * B.card := by
    obtain ⟨D', hD', hd'⟩ := exists_finset_preimage_with_total_multiplicity g (B.image α)
    let D := D'.image β.symm
    refine ⟨D, fun x => ?_, ?_⟩
    · rw [mem_image_symm_iff, hD', hEq, α.injective.mem_finset_image]
    · rw [show D = D'.image β.symm from rfl, Finset.sum_image β.symm.injective.injOn]
      simp_rw [he']
      rwa [Finset.card_image_of_injective _ α.injective] at hd'
  have hSupp : Function.support (fun z => localMultiplicity g z - 1) ⊆ (C' : Set (OnePoint ℂ)) := by
    intro x hx
    exact (Set.Finite.mem_toFinset _).2 (Nat.lt_of_sub_ne_zero hx)
  have hr := g.ramificationDegree_eq_two_mul_degree_sub_two
  rw [ramificationDegree_def, finsum_eq_sum_of_support_subset _ hSupp] at hr
  have hRH : (∑ x ∈ C, (e x - 1)) = 2 * (degree g - 1) := by
    rw [show C = C'.image β.symm from rfl, Finset.sum_image β.symm.injective.injOn]
    simp_rw [he']
    omega
  exact exists_unramified_preimage_outside_marks_of_four f e A C (degree g) hd hf hpos hA hC hfibre hRH hex

end Thurston
