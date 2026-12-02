module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Image

@[expose] public section

/-! # Choosing one limiting chart for each marked partition -/

namespace Thurston

/-- Two limiting charts have the same partition when they identify
exactly the same pairs of marked labels. -/
def limitingPartitionSetoid {V J X : Type*} (u : V → J → X) : Setoid V where
  r i j := ∀ k l, u i k = u i l ↔ u j k = u j l
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h k l => (h k l).symm,
    fun h h' k l => (h k l).trans (h' k l)⟩

/-- Among a finite collection of normalisations, one can retain exactly
one chart for each distinct limiting partition of the labels. -/
theorem exists_finset_representatives_of_limiting_partitions
    {V J X : Type*} [Finite V] (u : V → J → X) :
    ∃ W : Finset V,
      (∀ i, ∃ j ∈ W, (limitingPartitionSetoid u).r i j) ∧
      ∀ i ∈ W, ∀ j ∈ W, (limitingPartitionSetoid u).r i j → i = j := by
  classical
  letI := Fintype.ofFinite V
  let S := limitingPartitionSetoid u
  let q (i : V) : Quotient S := Quotient.mk S i
  let W := Finset.univ.image (fun i => (q i).out)
  refine ⟨W, ?_, ?_⟩
  · intro i
    exact ⟨(q i).out, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
      Quotient.exact (Quotient.out_eq (q i)).symm⟩
  · intro i hi j hj h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    exact congrArg Quotient.out ((Quotient.out_eq (q a)).symm.trans
      ((Quotient.sound h).trans (Quotient.out_eq (q b))))

end Thurston
