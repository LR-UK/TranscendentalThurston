module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # A path reaching the frontier of an open annular band -/

open Set Filter Topology

namespace Thurston

/-- If a path starts in an open region and later leaves it, its first
exit is on the frontier and the preceding path stays in the region. -/
theorem exists_first_exit_frontier
    {X : Type*} [TopologicalSpace X] {G : ℝ → X} (hG : Continuous G)
    {V : Set X} (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b)
    (ha : G a ∈ V) (hb : G b ∉ V) :
    ∃ t, a < t ∧ t ≤ b ∧ G t ∈ frontier V ∧ MapsTo G (Ico a t) V := by
  let F : Set ℝ := Icc a b ∩ G ⁻¹' Vᶜ
  have hFc : IsClosed F := isClosed_Icc.inter (hV.isClosed_compl.preimage hG)
  have hFne : F.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hFbdd : BddBelow F := ⟨a, fun v hv => hv.1.1⟩
  let t := sInf F
  have htF : t ∈ F := hFc.csInf_mem hFne hFbdd
  have hGt : G t ∉ V := htF.2
  have hat : a < t := lt_of_le_of_ne htF.1.1 fun h => hGt (by rw [← h]; exact ha)
  have hbefore : MapsTo G (Ico a t) V := by
    intro v hv
    by_contra hn
    exact (not_le.2 hv.2) (csInf_le hFbdd ⟨⟨hv.1, hv.2.le.trans htF.1.2⟩, hn⟩)
  have htc : t ∈ closure (Ico a t) := by
    rw [closure_Ico hat.ne]
    exact right_mem_Icc.2 hat.le
  have hcl : G t ∈ closure V := closure_mono hbefore.image_subset
    (hG.continuousAt.continuousWithinAt.mem_closure_image htc)
  exact ⟨t, hat, htF.1.2, by rw [frontier, hV.interior_eq]; exact ⟨hcl, hGt⟩, hbefore⟩

end Thurston
