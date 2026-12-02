module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousOn
public import Thurston.Levy.CompatibleSheetLabels

@[expose] public section

/-! # Gluing the compatible chart placements on compact parts of the limiting cover -/

open Set Function Topology

noncomputable section

namespace Thurston

/-- Local placements of the compact part glue to an embedding when the
overlaps preserve all identifications and all separations. -/
theorem exists_compact_embedding_of_chart_placements
    {I K Y : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y]
    (O : I → Set K) (hO : ∀ i, IsOpen (O i)) (hCover : (⋃ i, O i) = univ)
    (b : I → K → Y) (hbc : ∀ i, ContinuousOn (b i) (O i))
    (hmatch : ∀ i j x y, x ∈ O i → y ∈ O j → (b i x = b j y ↔ x = y)) :
    ∃ E : K ↪ Y, IsClosedEmbedding E ∧ ∀ i x, x ∈ O i → E x = b i x := by
  classical
  have hc (x : K) : ∃ i, x ∈ O i := mem_iUnion.1 (hCover.symm ▸ mem_univ x)
  let E (x : K) := b (hc x).choose x
  have hE i x (hx : x ∈ O i) : E x = b i x :=
    (hmatch (hc x).choose i x x (hc x).choose_spec hx).2 rfl
  have he : Injective E := fun x y h =>
    (hmatch (hc x).choose (hc y).choose x y (hc x).choose_spec (hc y).choose_spec).1 h
  let emb : K ↪ Y := ⟨E, he⟩
  have hec : Continuous E := continuous_of_continuousOn_iUnion_of_isOpen
    (fun i => (hbc i).congr (fun x hx => hE i x hx)) hO hCover
  exact ⟨emb, hec.isClosedEmbedding he, hE⟩

/-- If the local placements preserve the one-step projections, their glued
embeddings do so on the entire compact part at each level. -/
theorem exists_commuting_compact_embeddings_of_chart_placements
    {J I : Type*} [Preorder J] {K Y : J → Type*}
    [∀ j, TopologicalSpace (K j)] [∀ j, CompactSpace (K j)]
    [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)]
    (O : (j : J) → I → Set (K j)) (hO : ∀ j i, IsOpen (O j i))
    (hCover : ∀ j, (⋃ i, O j i) = univ)
    (b : (j : J) → I → K j → Y j) (hbc : ∀ j i, ContinuousOn (b j i) (O j i))
    (hmatch : ∀ j i l x y, x ∈ O j i → y ∈ O j l → (b j i x = b j l y ↔ x = y))
    (πK : ∀ {j l : J}, j ≤ l → K l → K j) (πY : ∀ {j l : J}, j ≤ l → Y l → Y j)
    (hπ : ∀ {j l : J} (hle : j ≤ l) i x, x ∈ O l i →
      πK hle x ∈ O j i ∧ πY hle (b l i x) = b j i (πK hle x)) :
    ∃ E : (j : J) → K j ↪ Y j,
      (∀ j, IsClosedEmbedding (E j)) ∧ (∀ j i x, x ∈ O j i → E j x = b j i x) ∧
      ∀ {j l : J} (hle : j ≤ l) x, πY hle (E l x) = E j (πK hle x) := by
  classical
  choose E hc he using fun j => exists_compact_embedding_of_chart_placements
    (O j) (hO j) (hCover j) (b j) (hbc j) (hmatch j)
  refine ⟨E, hc, he, ?_⟩
  intro j l hle x
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((hCover l).symm ▸ mem_univ x)
  obtain ⟨hx, hproj⟩ := hπ hle i x hi
  rw [he l i x hi, he j i _ hx]
  exact hproj

end Thurston
