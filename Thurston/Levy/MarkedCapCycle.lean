module

public import Thurston.Combinatorics.CapOrder
public import Thurston.Combinatorics.LevyAssembly
public import Thurston.Obstruction.LevyCycle

@[expose] public section

/-! # Levy arrows from the bounded orders of the actual marked cap circles -/

open Set Finset Function SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {A : Finset S} {f : LocalMap S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- A chain of marked cap circles with the manuscript's bounded orders and
geometric one-step lifts contains a Levy cycle of distinct marked classes.
The representatives after the last cap may repeat that last representative. -/
theorem hasLevyCycle_of_ordered_cap_lifts
    (β : ℕ → CurveRep A) (d : ℕ → ℕ) (m : ℕ → ℤ) {r D : ℕ}
    (hpack : CurveClassPackingBound A r)
    (hdisj : ∀ i j, loopInt (β i).loop (β j).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 1 ≤ d j)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), 1 ≤ m j + 2)
    (hrec : ∀ j < r * (1 + Nat.log 2 D), m (j + 1) + 2 = (d j : ℤ) * (m j + 2))
    (hbound : m (r * (1 + Nat.log 2 D)) + 2 ≤ D) :
    HasLevyCycle hA := by
  classical
  let N := r * (1 + Nat.log 2 D)
  let x (j : ℕ) := (m j + 2).toNat
  let γ (j : ℕ) : SimpleClass A := Quotient.mk _ (β j)
  have hx j (hj : j ≤ N) : (x j : ℤ) = m j + 2 := Int.toNat_of_nonneg (by linarith [hm j hj])
  have hprod : ∏ j ∈ range N, d j ≤ D := by
    have he := prod_degree_le x (fun j => d (j - 1)) (n := N) (D := D)
      (by exact_mod_cast (show (1 : ℤ) ≤ x 0 by rw [hx 0 (Nat.zero_le _)]; exact hm 0 (Nat.zero_le _)))
      (fun j hj => by
        simp only [Nat.add_sub_cancel]
        exact_mod_cast (show (x (j + 1) : ℤ) = (d j : ℤ) * (x j : ℤ) by
          rw [hx (j + 1) (by omega), hx j (by omega)]
          exact hrec j hj))
      (by exact_mod_cast (show (x N : ℤ) ≤ D by rw [hx N le_rfl]; exact hbound))
    simpa using he
  have hfew (a : ℕ) : ((range (r + 1)).image fun t => γ (a + t)).card ≤ r := by
    let F := (range (r + 1)).image fun t => γ (a + t)
    change F.card ≤ r
    rw [← Fintype.card_coe F]
    let e := (Fintype.equivFin ↥F).symm
    apply hpack _ (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
    intro i j _
    obtain ⟨s, _, hs⟩ := mem_image.1 (e i).2
    obtain ⟨t, _, ht⟩ := mem_image.1 (e j).2
    change (↑(e i) : SimpleClass A).int (↑(e j) : SimpleClass A) = 0
    rw [← hs, ← ht]
    exact hdisj _ _
  obtain ⟨i, g, hg, hi, hloop, hdeg, hdistinct⟩ := exists_levy_cycle_indices d γ hpos hprod hfew
  let c (j : Fin g) := β (i + j.1)
  refine ⟨g, hg, c, ?_, ⟨fun j l => hdisj _ _, ?_⟩⟩
  · have hlt {j l : Fin g} (hjl : j < l) : γ (i + j.1) ≠ γ (i + l.1) := by
      apply hdistinct _ _ (by omega) (by omega) (by omega)
      intro h
      have h₂ := congrArg Prod.snd h
      omega
    intro j l he
    change γ (i + j.1) = γ (i + l.1) at he
    rcases lt_trichotomy j l with hjl | h | hlj
    · exact (hlt hjl he).elim
    · exact h
    · exact (hlt hlj he.symm).elim
  · intro j
    change ∃ L : GeometricLiftsInClass hA 1 (β (i + j.1)) (β (i + (cyclicPredecessor j).1)),
      L.1.choose.degree = 1
    by_cases h : j.1 = 0
    · have hj : i + (g - 1) < N := by omega
      obtain ⟨L, hL⟩ := hlift _ hj
      have hh : i + (g - 1) + 1 = i + g := by omega
      have hdeg' : L.1.choose.degree = 1 := hL.trans (hdeg _ (by omega) (by omega))
      have heq : UnorientedHomotopic (β (i + (g - 1) + 1)).loop (β i).loop := by
        rw [hh]
        exact Quotient.exact hloop.symm
      have hn : (cyclicPredecessor j).1 = g - 1 := by simp [cyclicPredecessor, h]
      rw [hn, h, Nat.add_zero]
      exact ⟨⟨L.1, L.2.trans heq⟩, hdeg'⟩
    · have hj : i + (j.1 - 1) < N := by omega
      obtain ⟨L, hL⟩ := hlift _ hj
      have hh : i + (j.1 - 1) + 1 = i + j.1 := by omega
      have heq : UnorientedHomotopic (β (i + (j.1 - 1) + 1)).loop (β (i + j.1)).loop := by
        rw [hh]
        exact UnorientedHomotopic.refl _
      have hn : (cyclicPredecessor j).1 = j.1 - 1 := by simp [cyclicPredecessor, h]
      rw [hn]
      exact ⟨⟨L.1, L.2.trans heq⟩, hL.trans (hdeg _ (by omega) (by omega))⟩

/-- The ordered cap lifts also give a Levy family with its predecessor map. -/
theorem exists_levyFamily_of_ordered_cap_lifts
    (β : ℕ → CurveRep A) (d : ℕ → ℕ) (m : ℕ → ℤ) {r D : ℕ}
    (hpack : CurveClassPackingBound A r)
    (hdisj : ∀ i j, loopInt (β i).loop (β j).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 1 ≤ d j)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), 1 ≤ m j + 2)
    (hrec : ∀ j < r * (1 + Nat.log 2 D), m (j + 1) + 2 = (d j : ℤ) * (m j + 2))
    (hbound : m (r * (1 + Nat.log 2 D)) + 2 ≤ D) :
    ∃ g : ℕ, 0 < g ∧ ∃ (c : Fin g → CurveRep A) (next : Fin g → Fin g),
      Injective (fun j => (Quotient.mk _ (c j) : SimpleClass A)) ∧ IsLevyFamily hA c next := by
  obtain ⟨g, hg, c, hi, hc⟩ := hasLevyCycle_of_ordered_cap_lifts hA β d m hpack hdisj
    hlift hpos hm hrec hbound
  exact ⟨g, hg, c, cyclicPredecessor, hi, hc⟩

end Thurston
