module

public import Mathlib.Topology.Separation.Regular

@[expose] public section

/-! # Disjoint neighbourhoods for a finite family -/

open Set

namespace Thurston

/-- A finite pairwise disjoint family of closed sets in a normal space
has pairwise disjoint open neighbourhoods. -/
theorem exists_disjoint_open_neighborhoods {X I : Type*} [TopologicalSpace X]
    [NormalSpace X] [Finite I] (F : I → Set X) (hF : ∀ i, IsClosed (F i))
    (hDis : Pairwise (fun i j => Disjoint (F i) (F j))) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, F i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  have hSep (i j : I) :
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F i ⊆ U ∧ F j ⊆ V ∧
        (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun hn =>
        (hn hij).elim⟩
    · obtain ⟨U, V, hU, hV, hIU, hJV, hUV⟩ := normal_separation (hF i) (hF j) (hDis hij)
      exact ⟨U, V, hU, hV, hIU, hJV, fun _ => hUV⟩
  choose U V hU hV hIU hJV hUV using hSep
  refine ⟨fun i => (⋂ j, U i j) ∩ ⋂ j, V j i, ?_, ?_, ?_⟩
  · exact fun i => (isOpen_iInter_of_finite (hU i)).inter
      (isOpen_iInter_of_finite fun j => hV j i)
  · exact fun i x hx => ⟨mem_iInter.2 fun j => hIU i j hx,
      mem_iInter.2 fun j => hJV j i hx⟩
  · intro i j hij
    exact (hUV i j hij).mono (fun _ hx => mem_iInter.1 hx.1 j)
      (fun _ hx => mem_iInter.1 hx.2 i)

end Thurston