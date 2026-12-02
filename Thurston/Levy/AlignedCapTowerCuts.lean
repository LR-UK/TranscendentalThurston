module

public import Thurston.Levy.EndAtlasFiniteOrders
public import Thurston.Levy.NonvanishingCapCollar
public import Thurston.Levy.TowerCapRadii

@[expose] public section

/-! # Simultaneous cuts and orders of the finite aligned limit covers -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u v

/-- All the orders in a tower of finite aligned covers can be used at
one system of compatible cap radii and one larger system of buffered
cuts. The two radii are chosen after the finite meromorphic orders
are known. -/
theorem exists_cap_cuts_of_aligned_end_tower
    {n : ℕ} {B : Type v} {X : Fin (n + 1) → Type u}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, T2Space (X j)] [∀ j, ConnectedSpace (X j)]
    [∀ j, SecondCountableTopology (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    (D : ∀ j, PuncturedEndAtlas (X j)) (x : ∀ j, X j)
    (p : ∀ j : Fin n, X j.succ → X j.castSucc)
    (κ : ∀ j : Fin n, (D j.succ).Index → (D j.castSucc).Index)
    (d : ∀ j : Fin n, (D j.succ).Index → ℕ) (hd : ∀ j i, 0 < d j i)
    (hPow : ∀ (j : Fin n) i z, p j ((D j.succ).cap i z) =
      (D j.castSucc).cap (κ j i) (puncturedDiscPow (hd j i).ne' z))
    (hCoverEnds : ∀ (j : Fin n) y, p j y ∈ ⋃ i, range ((D j.castSucc).cap i) →
      ∃ i, y ∈ range ((D j.succ).cap i))
    (G : ∀ j, X j → B) (hG : ∀ j x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G j) x)
    (hGP : ∀ j : Fin n, G j.castSucc ∘ p j = G j.succ)
    {q : B → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (R : ∀ j, X j → ℂ → ℂ) (hR : ∀ j, IsHolQuadDiff (R j))
    (hRfin : ∀ j, quadDiffNorm (R j) ≠ ⊤) (hRne : ∀ j, R j ≠ 0)
    (c : Fin (n + 1) → ℝ) (hc : ∀ j, 0 < c j)
    (hAlign : ∀ j y, ∀ z ∈ pbDom (G j) univ y, R j y z = (c j : ℂ) * pbQD q (G j) y z)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let I (j) := (D j).Index
    letI (j : Fin (n + 1)) : Fintype (I j) := @Fintype.ofFinite (I j) (D j).index_finite
    let a (j) (i : I j) (z : ℂ) := pbQD (R j) (puncturedEndChart (D j).cap (D j).embedding i).symm z z
    ∃ (ε₀ : ℝ) (m : ∀ j, I j → ℤ), 0 < ε₀ ∧ ε₀ ≤ ε ∧
      (∀ j i z, z ∈ ball (0 : ℂ) ε₀ \ {0} → a j i z ≠ 0) ∧
      (∀ j i, MeromorphicAt (a j i) 0 ∧ meromorphicOrderAt (a j i) 0 = (m j i : WithTop ℤ) ∧ -1 ≤ m j i) ∧
      (∀ j, HasGenus (PunctureFilling (D j).cap) 0 → 4 ≤ (Finset.univ.filter fun i => m j i = -1).card) ∧
      (∀ (j : Fin n) i, m j.succ i + 2 = (d j i : ℤ) * (m j.castSucc (κ j i) + 2)) ∧
      ∃ r ∈ Ioo 0 ε₀, ∃ (ρ t : ∀ j, I j → ℝ)
        (α : ∀ j, I j → C(Circle, {z : ℂ // z ≠ 0})),
        (∀ i, ρ 0 i = r ∧ t 0 i = r / 2) ∧
        (∀ j i, 0 < t j i ∧ t j i < ρ j i ∧ ρ j i < 1) ∧
        (∀ (j : Fin n) i, ρ j.succ i ^ d j i = ρ j.castSucc (κ j i) ∧
          t j.succ i ^ d j i = t j.castSucc (κ j i)) ∧
        (∀ j i, nonzeroLoopDegree (α j i) = m j i + 2) ∧
        ∀ j i (z : Circle), (α j i z : ℂ) = a j i ((ρ j i : ℂ) * (z : ℂ)) *
          (Complex.I * ((ρ j i : ℂ) * (z : ℂ))) ^ 2 := by
  intro I a
  let (j : Fin (n + 1)) : Finite (I j) := (D j).index_finite
  let (j : Fin (n + 1)) : Fintype (I j) := @Fintype.ofFinite (I j) (D j).index_finite
  choose m hOrd hFour using fun j => exists_finite_orders_of_cap_atlas (D j) (x j) (hR j) (hRfin j) (hRne j)
  have hRec (j : Fin n) (i : I j.succ) :
      m j.succ i + 2 = (d j i : ℤ) * (m j.castSucc (κ j i) + 2) := by
    let E : PuncturedEndAtlasStep (D j.castSucc) (p j) :=
      ⟨D j.succ, κ j, d j, hd j, hPow j, hCoverEnds j⟩
    exact cap_order_add_two_eq_of_aligned_end_atlas (D j.castSucc) E (hGP j)
      (hG j.castSucc) (hG j.succ) hq (hR j.castSucc) (hR j.succ)
      (by exact_mod_cast (hc j.castSucc).ne') (by exact_mod_cast (hc j.succ).ne')
      (hAlign j.castSucc) (hAlign j.succ) i (hOrd j.castSucc (κ j i)).1
      (hOrd j.castSucc (κ j i)).2.1 (hOrd j.succ i).2.1
  let J := (j : Fin (n + 1)) × I j
  obtain ⟨ε', hε', hNonzero⟩ := exists_common_punctured_disc_ne_zero (fun i : J => a i.1 i.2)
    (fun i => m i.1 i.2) (fun i => (hOrd i.1 i.2).1) (fun i => (hOrd i.1 i.2).2.1)
  let ε₀ := min ε ε'
  have hε₀ : 0 < ε₀ := lt_min hε hε'.1
  refine ⟨ε₀, m, hε₀, min_le_left _ _, ?_, hOrd, hFour, hRec, ?_⟩
  · intro j i z hz
    exact hNonzero ⟨j, i⟩ z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  · exact exists_tower_cap_cut_and_buffer_radii κ d hd a m
      (fun j i => (hOrd j i).1) (fun j i => (hOrd j i).2.1) hε₀ ((min_le_left _ _).trans hε₁)

end Thurston
