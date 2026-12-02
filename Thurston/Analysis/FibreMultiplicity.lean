module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Uniform fibre multiplicity on compact sets (stage 6, item 4)

**Lemma** (`exists_ncard_fibre_le`). Let `f` be locally injective at every point of a compact set
`K`. Then the fibres of `f` meet `K` in uniformly boundedly many points: `|K ∩ f⁻¹(y)| ≤ N` for
all `y`.

**Proof.** Cover `K` by finitely many injectivity neighbourhoods `U_1, …, U_N`. Each contains at
most one point of a fibre, and assigning to a fibre point one `U_i` containing it is injective.

The blueprint (stage 6) combines this with the holomorphic submean bound on buffered discs. The
result is a single inverse branch carrying definite mass.
-/

open Set Filter Topology

namespace Thurston

/-- **Uniform bound on fibre multiplicity over a compact set.** -/
theorem exists_ncard_fibre_le {X Y : Type*} [TopologicalSpace X] {f : X → Y} {K : Set X}
    (hK : IsCompact K) (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ N : ℕ, ∀ y, (K ∩ f ⁻¹' {y}).Finite ∧ (K ∩ f ⁻¹' {y}).ncard ≤ N := by
  classical
  choose! U hU hinj using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover U hU
  refine ⟨t.card, fun y => ?_⟩
  -- assign to each fibre point a centre of a neighbourhood containing it
  have hex : ∀ z ∈ K, ∃ x ∈ t, z ∈ U x := fun z hz => by
    simpa using hcover hz
  choose! c hct hcU using hex
  have hmaps : ∀ z ∈ K ∩ f ⁻¹' {y}, c z ∈ (t : Set X) := fun z hz => hct z hz.1
  have hinjc : InjOn c (K ∩ f ⁻¹' {y}) := by
    intro z₁ h₁ z₂ h₂ h
    have hz₂ : z₂ ∈ U (c z₁) := by rw [h]; exact hcU z₂ h₂.1
    have hf : f z₁ = f z₂ := by
      have e₁ : f z₁ = y := h₁.2
      have e₂ : f z₂ = y := h₂.2
      rw [e₁, e₂]
    exact hinj (c z₁) (htK _ (hct z₁ h₁.1)) (hcU z₁ h₁.1) hz₂ hf
  have hfin : (K ∩ f ⁻¹' {y}).Finite :=
    Finite.of_finite_image (t.finite_toSet.subset (image_subset_iff.2 hmaps)) hinjc
  refine ⟨hfin, ?_⟩
  calc (K ∩ f ⁻¹' {y}).ncard ≤ (t : Set X).ncard :=
        ncard_le_ncard_of_injOn c hmaps hinjc t.finite_toSet
    _ = t.card := ncard_coe_finset t

end Thurston
