module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! # Components of a region with a prescribed boundary (band route A, assembly)

Let `U ⊆ ℂ` be open and connected, and `S ⊆ U` with:
- `S` relatively closed in `U`;
- every point of `S` outside a set `B` is an interior point of `S`;
- `S ≠ U`.

* `subset_of_disjoint_boundary`: a connected `D ⊆ U` missing `B` and meeting `S` lies in `S`.
* `connectedComponentIn_meets_boundary`: every component of `S` meets `B`. Otherwise the component
  would be open and relatively closed in the connected `U`.
* `subset_connectedComponentIn_of_disjoint_boundary`: a connected `D ⊆ U` missing `B` and meeting a
  component of `S` lies in that component.
* `exists_line_image_subset`: the case analysis of the injectivity argument. Let `H` be a
  homeomorphism of `U` (with inverse `H'`) moving `B = ℓ₁ ∪ ℓ₂` off itself in both directions,
  with `z, H z ∈ S`. Then `H` or `H'` maps one of the connected sets `ℓᵢ` into `S`.
-/

open Set Metric Topology

noncomputable section

namespace Thurston

variable {U S B : Set ℂ}

/-- **A connected set missing the boundary and meeting `S` lies in `S`.** -/
theorem subset_of_disjoint_boundary (hrel : ∀ v ∈ U, v ∈ closure S → v ∈ S)
    (hint : ∀ v ∈ S, v ∉ B → S ∈ 𝓝 v) {D : Set ℂ} (hD : IsPreconnected D) (hDU : D ⊆ U)
    (hDB : Disjoint D B) (hDS : (D ∩ S).Nonempty) : D ⊆ S := by
  have hcover : D ⊆ interior S ∪ (closure S)ᶜ := fun d hd => by
    by_cases hc : d ∈ closure S
    · exact Or.inl (mem_interior_iff_mem_nhds.2
        (hint d (hrel d (hDU hd) hc) (disjoint_left.1 hDB hd)))
    · exact Or.inr hc
  have hdisj : Disjoint (interior S) (closure S)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  obtain ⟨x, hxD, hxS⟩ := hDS
  have hx : x ∈ interior S :=
    mem_interior_iff_mem_nhds.2 (hint x hxS (disjoint_left.1 hDB hxD))
  exact (hD.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hcover
    ⟨x, hxD, hx⟩).trans interior_subset

/-- **Every component meets the boundary.** -/
theorem connectedComponentIn_meets_boundary (hU : IsOpen U) (hUc : IsPreconnected U)
    (hSU : S ⊆ U) (hrel : ∀ v ∈ U, v ∈ closure S → v ∈ S) (hint : ∀ v ∈ S, v ∉ B → S ∈ 𝓝 v)
    (hne : ∃ v ∈ U, v ∉ S) {z : ℂ} (hz : z ∈ S) : (connectedComponentIn S z ∩ B).Nonempty := by
  by_contra hC
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hC
  set C := connectedComponentIn S z with hCdef
  have hCS : C ⊆ S := connectedComponentIn_subset S z
  -- `C` is open
  have hCo : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 (hint p (hCS hp) (disjoint_left.1 hC hp))
    have hball : ball p r ⊆ C := by
      have := (convex_ball p r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hrS
      rwa [← connectedComponentIn_eq hp] at this
    exact Filter.mem_of_superset (ball_mem_nhds p hr) hball
  -- `C` is relatively closed in `U`
  have hCcl : ∀ q ∈ U, q ∈ closure C → q ∈ C := fun q hqU hq => by
    have hqS : q ∈ S := hrel q hqU (closure_mono hCS hq)
    have hpre : IsPreconnected (insert q C) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert q C)
        (insert_subset hq subset_closure)
    have := hpre.subset_connectedComponentIn (mem_insert_of_mem q (mem_connectedComponentIn hz))
      (insert_subset hqS hCS)
    rw [← connectedComponentIn_eq (mem_connectedComponentIn hz)] at this
    exact this (mem_insert q C)
  -- `U` connected forces `U ⊆ C`
  have hcover : U ⊆ C ∪ (closure C)ᶜ := fun q hq => by
    by_cases h : q ∈ closure C
    · exact Or.inl (hCcl q hq h)
    · exact Or.inr h
  have hdisj : Disjoint C (closure C)ᶜ := disjoint_compl_right.mono_left subset_closure
  have hUC := hUc.subset_left_of_subset_union hCo isClosed_closure.isOpen_compl hdisj hcover
    ⟨z, hSU hz, mem_connectedComponentIn hz⟩
  obtain ⟨v, hvU, hvS⟩ := hne
  exact hvS (hCS (hUC hvU))

/-- **A connected set missing the boundary and meeting a component lies in it.** -/
theorem subset_connectedComponentIn_of_disjoint_boundary
    (hrel : ∀ v ∈ U, v ∈ closure S → v ∈ S) (hint : ∀ v ∈ S, v ∉ B → S ∈ 𝓝 v) {z : ℂ}
    {D : Set ℂ} (hD : IsPreconnected D) (hDU : D ⊆ U) (hDB : Disjoint D B)
    (hDC : (D ∩ connectedComponentIn S z).Nonempty) : D ⊆ connectedComponentIn S z := by
  obtain ⟨x, hxD, hxC⟩ := hDC
  have hDS := subset_of_disjoint_boundary hrel hint hD hDU hDB
    ⟨x, hxD, connectedComponentIn_subset S z hxC⟩
  rw [connectedComponentIn_eq hxC]
  exact hD.subset_connectedComponentIn hxD hDS

/-- **The case analysis.** A homeomorphism `H` of `U` (inverse `H'`) moving the boundary
`B = ℓ₁ ∪ ℓ₂` off itself in both directions, with `z, H z ∈ S`, maps a boundary piece into `S`,
or its inverse does. -/
theorem exists_line_image_subset (hU : IsOpen U) (hUc : IsPreconnected U) (hSU : S ⊆ U)
    (hrel : ∀ v ∈ U, v ∈ closure S → v ∈ S) {ℓ₁ ℓ₂ : Set ℂ}
    (hint : ∀ v ∈ S, v ∉ ℓ₁ ∪ ℓ₂ → S ∈ 𝓝 v) (hne : ∃ v ∈ U, v ∉ S)
    (hℓ₁ : IsPreconnected ℓ₁) (hℓ₂ : IsPreconnected ℓ₂) (hℓU : ℓ₁ ∪ ℓ₂ ⊆ U)
    {H H' : ℂ → ℂ} (hHU : MapsTo H U U) (hH'U : MapsTo H' U U) (hHc : ContinuousOn H U)
    (hH'c : ContinuousOn H' U) (hHH' : ∀ v ∈ U, H (H' v) = v) (hH'H : ∀ v ∈ U, H' (H v) = v)
    (hHB : Disjoint (H '' (ℓ₁ ∪ ℓ₂)) (ℓ₁ ∪ ℓ₂)) (hH'B : Disjoint (H' '' (ℓ₁ ∪ ℓ₂)) (ℓ₁ ∪ ℓ₂))
    {z : ℂ} (hz : z ∈ S) (hHz : H z ∈ S) :
    (H '' ℓ₁ ⊆ S ∨ H '' ℓ₂ ⊆ S) ∨ (H' '' ℓ₁ ⊆ S ∨ H' '' ℓ₂ ⊆ S) := by
  set B := ℓ₁ ∪ ℓ₂
  set Cz := connectedComponentIn S z
  set Cz' := connectedComponentIn S (H z)
  have hCzS : Cz ⊆ S := connectedComponentIn_subset S z
  have hCz'S : Cz' ⊆ S := connectedComponentIn_subset S (H z)
  -- images of the pieces are connected, lie in `U` and miss `B`
  have himg : ∀ (F : ℂ → ℂ), ContinuousOn F U → MapsTo F U U → Disjoint (F '' B) B →
      ∀ ℓ ⊆ B, IsPreconnected ℓ → IsPreconnected (F '' ℓ) ∧ F '' ℓ ⊆ U ∧ Disjoint (F '' ℓ) B :=
    fun F hFc hFU hFB ℓ hℓB hℓ =>
      ⟨hℓ.image F (hFc.mono (hℓB.trans hℓU)), (image_mono (hℓB.trans hℓU)).trans hFU.image_subset,
        hFB.mono_left (image_mono hℓB)⟩
  by_cases hcase : (Cz' ∩ H '' B).Nonempty
  · -- some `H ℓᵢ` meets `Cz'`, hence lies in it
    left
    obtain ⟨_, hpC, v, hvB, rfl⟩ := hcase
    rcases hvB with hv | hv
    · obtain ⟨hc, hsub, hdj⟩ := himg H hHc hHU hHB ℓ₁ subset_union_left hℓ₁
      exact Or.inl ((subset_connectedComponentIn_of_disjoint_boundary hrel hint hc hsub hdj
        ⟨_, mem_image_of_mem H hv, hpC⟩).trans hCz'S)
    · obtain ⟨hc, hsub, hdj⟩ := himg H hHc hHU hHB ℓ₂ subset_union_right hℓ₂
      exact Or.inr ((subset_connectedComponentIn_of_disjoint_boundary hrel hint hc hsub hdj
        ⟨_, mem_image_of_mem H hv, hpC⟩).trans hCz'S)
  · -- `H'(Cz') ⊆ Cz`, and `Cz'` meets `B`, so some `H' ℓᵢ` meets `Cz`
    right
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hcase
    have hD : IsPreconnected (H' '' Cz') :=
      isPreconnected_connectedComponentIn.image H' (hH'c.mono (hCz'S.trans hSU))
    have hDU : H' '' Cz' ⊆ U := (image_mono (hCz'S.trans hSU)).trans hH'U.image_subset
    have hDB : Disjoint (H' '' Cz') B := by
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hpB
      have hpU : p ∈ U := hSU (hCz'S hp)
      apply disjoint_left.1 hcase hp
      exact ⟨H' p, hpB, hHH' p hpU⟩
    have hDsub : H' '' Cz' ⊆ Cz :=
      subset_connectedComponentIn_of_disjoint_boundary hrel hint hD hDU hDB
        ⟨z, ⟨H z, mem_connectedComponentIn hHz, hH'H z (hSU hz)⟩, mem_connectedComponentIn hz⟩
    obtain ⟨p, hpC, hpB⟩ :=
      connectedComponentIn_meets_boundary hU hUc hSU hrel hint hne hHz
    have hH'p : H' p ∈ Cz := hDsub (mem_image_of_mem H' hpC)
    rcases hpB with hp | hp
    · obtain ⟨hc, hsub, hdj⟩ := himg H' hH'c hH'U hH'B ℓ₁ subset_union_left hℓ₁
      exact Or.inl ((subset_connectedComponentIn_of_disjoint_boundary hrel hint hc hsub hdj
        ⟨_, mem_image_of_mem H' hp, hH'p⟩).trans hCzS)
    · obtain ⟨hc, hsub, hdj⟩ := himg H' hH'c hH'U hH'B ℓ₂ subset_union_right hℓ₂
      exact Or.inr ((subset_connectedComponentIn_of_disjoint_boundary hrel hint hc hsub hdj
        ⟨_, mem_image_of_mem H' hp, hH'p⟩).trans hCzS)

end Thurston
