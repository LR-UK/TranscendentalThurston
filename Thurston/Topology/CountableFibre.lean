module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Bases

@[expose] public section

/-! # Countable fibres of local homeomorphisms (ray assembly, area clause)

In a second-countable space, the points of `s` over a given point under a map that is a local
homeomorphism on `s` form a countable set: choose for each such point a basic open set inside a
neighbourhood on which the map is injective; distinct points of the fibre get distinct basic sets.
Hence preimages of countable sets are countable.

* `IsLocalHomeomorphOn.countable_fibre`, `IsLocalHomeomorphOn.countable_inter_preimage`.
-/

open Set Topology TopologicalSpace

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Countable fibres.** -/
theorem IsLocalHomeomorphOn.countable_fibre [SecondCountableTopology X] {f : X → Y} {s : Set X}
    (hf : IsLocalHomeomorphOn f s) (y : Y) : (s ∩ f ⁻¹' {y}).Countable := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  have hpick : ∀ x ∈ s ∩ f ⁻¹' {y}, ∃ b ∈ B, x ∈ b ∧
      ∃ e : OpenPartialHomeomorph X Y, b ⊆ e.source ∧ f = e := fun x hx => by
    obtain ⟨e, hxe, rfl⟩ := hf x hx.1
    obtain ⟨b, hb, hxb, hbe⟩ := hB.exists_subset_of_mem_open hxe e.open_source
    exact ⟨b, hb, hxb, e, hbe, rfl⟩
  choose! β hβB hxβ e hβe hfe using hpick
  refine MapsTo.countable_of_injOn (fun x hx => hβB x hx) (fun x hx x' hx' hxx' => ?_) hBc
  have hx's : x' ∈ (e x hx).source := hβe x hx (hxx' ▸ hxβ x' hx')
  have hxs : x ∈ (e x hx).source := hβe x hx (hxβ x hx)
  refine (e x hx).injOn hxs hx's ?_
  rw [← hfe x hx]
  exact hx.2.trans hx'.2.symm

/-- **Preimages of countable sets** under a local homeomorphism on `s`, intersected with `s`. -/
theorem IsLocalHomeomorphOn.countable_inter_preimage [SecondCountableTopology X] {f : X → Y}
    {s : Set X} (hf : IsLocalHomeomorphOn f s) {C : Set Y} (hC : C.Countable) :
    (s ∩ f ⁻¹' C).Countable := by
  have : s ∩ f ⁻¹' C = ⋃ y ∈ C, s ∩ f ⁻¹' {y} := by
    ext x; simp
  rw [this]
  exact hC.biUnion fun y _ => IsLocalHomeomorphOn.countable_fibre hf y

end Thurston
