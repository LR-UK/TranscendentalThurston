module

public import Thurston.Levy.StabilisingSubgroups
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

/-! # Simultaneous equality and inequality tests for finitely many named sheets -/

open Set Function Filter

namespace Thurston

variable {G X : Type*} [Group G]

/-- The based loops whose monodromy fixes the chosen point of the fibre. -/
def monodromyStabilizer (ρ : G →* Equiv.Perm X) (a : X) : Subgroup G :=
  (MulAction.stabilizer (Equiv.Perm X) a).comap ρ

/-- Equality of two named sheets is the closed-lift test for the loop formed
by following one name and returning along the other. -/
theorem monodromy_apply_eq_iff (ρ : G →* Equiv.Perm X) (a : X) (g h : G) :
    ρ g a = ρ h a ↔ g⁻¹ * h ∈ monodromyStabilizer ρ a := by
  change ρ g a = ρ h a ↔ ρ (g⁻¹ * h) a = a
  rw [map_mul, map_inv, Equiv.Perm.mul_apply]
  constructor
  · intro e
    rw [← e]
    exact (ρ g).symm_apply_apply a
  · intro e
    have he := congrArg (ρ g) e
    rw [Equiv.Perm.inv_def, (ρ g).apply_symm_apply] at he
    exact he.symm

/-- At each sufficiently late stage, the finitely many named limiting sheets
inject into the actual fibre, including all agreements between path labels. -/
theorem eventually_exists_embedding_of_finite_sheet_labels {I : Type*} [Finite I]
    {X : ℕ → Type*} (ρ : (n : ℕ) → G →* Equiv.Perm (X n)) (a : (n : ℕ) → X n)
    (K : Subgroup G) (hK : ∀ g : G, ∀ᶠ n in atTop, g ∈ monodromyStabilizer (ρ n) (a n) ↔ g ∈ K)
    (labels : I → G) :
    let L (i : I) := (QuotientGroup.mk (labels i) : G ⧸ K)
    ∀ᶠ n in atTop, ∃ E : range L ↪ X n, ∀ i, E ⟨L i, mem_range_self i⟩ = ρ n (labels i) (a n) := by
  classical
  intro L
  have hst : ∀ᶠ n in atTop, ∀ i j : I,
      ρ n (labels i) (a n) = ρ n (labels j) (a n) ↔ L i = L j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    filter_upwards [hK ((labels i)⁻¹ * labels j)] with n hn
    exact (monodromy_apply_eq_iff (ρ n) (a n) _ _).trans (hn.trans QuotientGroup.eq.symm)
  filter_upwards [hst] with n hn
  let F (z : range L) := ρ n (labels z.2.choose) (a n)
  have hFi : Injective F := by
    intro u v huv
    apply Subtype.ext
    exact u.2.choose_spec.symm.trans (((hn _ _).1 huv).trans v.2.choose_spec)
  refine ⟨⟨F, hFi⟩, fun i => ?_⟩
  let z : range L := ⟨L i, mem_range_self i⟩
  exact (hn z.2.choose i).2 z.2.choose_spec

end Thurston
