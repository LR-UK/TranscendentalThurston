module

public import Thurston.Topology.BandPieces
public import Thurston.Topology.AnnulusWinding
public import Thurston.Modulus.PlanarSerial

@[expose] public section

/-! # The planar band of finitely many nested rings (band route A, P2)

Let `R_i = ringRegion (O i) (I i)` (`i` in a finite type) be ring regions between Jordan curves
around `0`, with:
- the `R_i` pairwise disjoint;
- each `R_i` disjoint from the curves of the other rings;
- the curves of different rings disjoint.

The filled hulls of the outer curves are totally ordered by inclusion, and so are those of the inner
curves. Choose `O_max` with the largest and `I_min` with the smallest filled hull.

**Theorem** (`exists_band_sum_le`). Every `R_i` lies in the band `B = ringRegion O_max I_min` and
separates it, so (planar serial inequality, `confMod_finset_sum_le`) `∑ Mod(R_i) ≤ Mod(B)`.
-/

open Set Metric Topology TauCeti

noncomputable section

namespace Thurston

/-- Filled hulls of disjoint Jordan curves around a common point are comparable. -/
theorem filledHull_comparable {C D : Set ℂ} (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hCD : Disjoint C D) {p : ℂ} (hpC : p ∈ filledHull C) (hpD : p ∈ filledHull D) :
    filledHull C ⊆ filledHull D ∨ filledHull D ⊆ filledHull C := by
  rcases jordan_nested_of_disjoint hC hD hCD hpC hpD with h | h
  · exact Or.inr ((filledHull_subset_inside hC hD h).trans sdiff_subset)
  · exact Or.inl ((filledHull_subset_inside hD hC h).trans sdiff_subset)

/-- **The planar band of finitely many nested rings.** -/
theorem exists_band_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] (O I : ι → Set ℂ)
    (hO : ∀ i, IsJordanCurve (O i)) (hI : ∀ i, IsJordanCurve (I i))
    (hin : ∀ i, I i ⊆ filledHull (O i) \ O i) (h0 : ∀ i, (0 : ℂ) ∈ filledHull (I i))
    (hne : ∀ i, (ringRegion (O i) (I i)).Nonempty)
    (hOO : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hII : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hOI : ∀ i j, i ≠ j → Disjoint (O i) (I j))
    (hRO : ∀ i j, i ≠ j → Disjoint (ringRegion (O i) (I i)) (O j))
    (hRR : ∀ i j, i ≠ j → Disjoint (ringRegion (O i) (I i)) (ringRegion (O j) (I j))) :
    ∃ j m : ι, I m ⊆ filledHull (O j) \ O j ∧
      (∀ i, ringRegion (O i) (I i) ⊆ ringRegion (O j) (I m)) ∧
      ∑ i, confMod (ringRegion (O i) (I i)) ≤ confMod (ringRegion (O j) (I m)) := by
  have hfhI : ∀ i, filledHull (I i) ⊆ filledHull (O i) := fun i =>
    (filledHull_subset_inside (hO i) (hI i) (hin i)).trans sdiff_subset
  have h0O : ∀ i, (0 : ℂ) ∈ filledHull (O i) := fun i => hfhI i (h0 i)
  -- comparability
  have hcompO : ∀ i j, filledHull (O i) ⊆ filledHull (O j) ∨ filledHull (O j) ⊆ filledHull (O i) :=
    fun i j => by
      by_cases hij : i = j
      · subst hij; exact Or.inl le_rfl
      · exact filledHull_comparable (hO i) (hO j) (hOO i j hij) (h0O i) (h0O j)
  have hcompI : ∀ i j, filledHull (I i) ⊆ filledHull (I j) ∨ filledHull (I j) ⊆ filledHull (I i) :=
    fun i j => by
      by_cases hij : i = j
      · subst hij; exact Or.inl le_rfl
      · exact filledHull_comparable (hI i) (hI j) (hII i j hij) (h0 i) (h0 j)
  -- the extreme curves
  obtain ⟨j, -, hjmax⟩ := Set.Finite.exists_maximalFor (fun i => filledHull (O i)) univ
    finite_univ univ_nonempty
  obtain ⟨m, -, hmmin⟩ := Set.Finite.exists_minimalFor (fun i => filledHull (I i)) univ
    finite_univ univ_nonempty
  have hmax : ∀ i, filledHull (O i) ⊆ filledHull (O j) := fun i =>
    (hcompO i j).elim id fun h => hjmax (mem_univ i) h
  have hmin : ∀ i, filledHull (I m) ⊆ filledHull (I i) := fun i =>
    (hcompI m i).elim id fun h => hmmin (mem_univ i) h
  -- the band
  have hIOm : I m ⊆ filledHull (O j) \ O j := by
    intro y hy
    refine ⟨hmax m (hfhI m (subset_filledHull hy)), fun hyO => ?_⟩
    by_cases hjm : j = m
    · subst hjm; exact (hin j hy).2 hyO
    · exact disjoint_left.1 (hOI j m hjm) hyO hy
  have hsub : ∀ i, ringRegion (O i) (I i) ⊆ ringRegion (O j) (I m) := by
    intro i y hy
    refine ⟨⟨hmax i hy.1.1, fun hyO => ?_⟩, fun hyI => hy.2 (hmin i hyI)⟩
    by_cases hij : i = j
    · subst hij; exact hy.1.2 hyO
    · exact disjoint_left.1 (hRO i j hij) hy hyO
  refine ⟨j, m, hIOm, hsub, ?_⟩
  have hB := isDoublyConnected_ringRegion (hO j) (hI m) hIOm
    ((hne j).mono (hsub j))
  have := confMod_finset_sum_le (Finset.univ : Finset ι) hB
    (fun i _ => isDoublyConnected_ringRegion (hO i) (hI i) (hin i) (hne i))
    (fun i _ => hsub i)
    (fun i _ i' _ hii' => hRR i i' hii')
    (fun i _ => separatesComplement_ringRegion (hO j) (hI m) hIOm (hO i) (hI i) (hin i)
      (hmin i) (hmax i))
  simpa using this

end Thurston
