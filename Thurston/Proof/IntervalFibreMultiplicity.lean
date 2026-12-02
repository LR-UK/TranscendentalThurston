module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace Thurston

/-- Counts of points in the fibres of a continuous real-valued
function on a compact interval are measurable. -/
theorem measurable_interval_fibre_encard {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Measurable (fun y => (Icc a b ∩ f ⁻¹' {y}).encard) := by
  classical
  let J := Icc a b
  letI : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : J → ℝ := fun x => f x
  have hF : Continuous F := hf.domRestrict
  let C (y : ℝ) := (J ∩ f ⁻¹' {y}).encard
  have hLevel (n : ℕ) : MeasurableSet {y | (n : ℕ∞) ≤ C y} := by
    cases n with
    | zero => simp [C]
    | succ n =>
      let Q (m : ℕ) : Set (Fin (n + 1) → J) :=
        {p | (∀ i, F (p i) = F (p 0)) ∧
          ∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (p i : ℝ) (p j : ℝ)}
      have hQ (m : ℕ) : IsClosed (Q m) := by
        change IsClosed ({p : Fin (n + 1) → J | ∀ i : Fin (n + 1), F (p i) = F (p 0)} ∩
          {p : Fin (n + 1) → J | ∀ i j : Fin (n + 1), i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (p i : ℝ) (p j : ℝ)})
        apply IsClosed.inter
        · simp only [setOf_forall]
          exact isClosed_iInter fun i => isClosed_eq (hF.comp (continuous_apply i))
            (hF.comp (continuous_apply 0))
        · simp only [setOf_forall]
          exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le continuous_const
              ((continuous_subtype_val.comp (continuous_apply i)).dist
                (continuous_subtype_val.comp (continuous_apply j)))
      let E (p : Fin (n + 1) → J) := F (p 0)
      have hEq : {y | ((n + 1 : ℕ) : ℕ∞) ≤ C y} = ⋃ m, E '' Q m := by
        ext y
        constructor
        · intro h
          obtain ⟨p, hp, hi⟩ := (Set.le_encard_iff_exists_fin_injective _ _).1 h
          have hLim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
            simpa [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
              (tendsto_add_atTop_nat 1)
          have hAll : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin (n + 1), i ≠ j →
              1 / ((m : ℝ) + 1) ≤ dist (p i) (p j) := by
            refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
            by_cases hij : i = j
            · exact Eventually.of_forall fun _ h => False.elim (h hij)
            · exact (hLim.eventually_lt_const (dist_pos.2 (fun h => hij (hi h)))).mono
                fun _ hm _ => hm.le
          obtain ⟨m, hm⟩ := hAll.exists
          exact mem_iUnion.2 ⟨m, fun i => ⟨p i, (hp i).1⟩,
            ⟨fun i => (hp i).2.trans (hp 0).2.symm, hm⟩, (hp 0).2⟩
        · intro hy
          obtain ⟨m, p, hp, hpy⟩ := mem_iUnion.1 hy
          apply (Set.le_encard_iff_exists_fin_injective _ _).2
          refine ⟨fun i => (p i : ℝ), fun i => ⟨(p i).2, (hp.1 i).trans hpy⟩, ?_⟩
          intro i j hij
          by_contra hn
          have hPos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          have hSep := hp.2 i j hn
          change (p i : ℝ) = (p j : ℝ) at hij
          rw [hij, dist_self] at hSep
          exact hPos.not_ge hSep
      rw [hEq]
      exact MeasurableSet.iUnion fun m =>
        ((hQ m).isCompact.image (hF.comp (continuous_apply 0))).measurableSet
  apply ENat.measurable_iff.2
  intro n
  have hEq : C ⁻¹' {↑n} = {y | (n : ℕ∞) ≤ C y} \ {y | ((n + 1 : ℕ) : ℕ∞) ≤ C y} := by
    ext y
    change C y = (n : ℕ∞) ↔ (n : ℕ∞) ≤ C y ∧ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ C y
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self n⟩
    · rintro ⟨h₁, h₂⟩
      exact h₁.antisymm' ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).1 (by exact_mod_cast lt_of_not_ge h₂))
  exact hEq ▸ (hLevel n).diff (hLevel (n + 1))

end Thurston

