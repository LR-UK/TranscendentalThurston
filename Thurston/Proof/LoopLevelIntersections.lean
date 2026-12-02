module

public import TauCeti.Topology.Circle.Loop
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

open Set Function TauCeti
open scoped unitInterval

namespace Thurston

/-- Each meeting with a simple loop can be counted in a fibre of a
finite family of local real coordinates for the other loop. -/
theorem loop_intersections_encard_le_sum_fibre_encards
    {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (α β : C(Circle, X)) (hα : Injective α)
    (a b : ι → ℝ) (f : ι → ℝ → ℝ) (t : ℝ)
    (hCover : ∀ z : Circle, β z ∈ range α →
      ∃ (i : ι) (u : I), (u : ℝ) ∈ Icc (a i) (b i) ∧
        unitToCircle u = z ∧ f i u = t) :
    {p : Circle × Circle | α p.1 = β p.2}.encard ≤
      ∑ i, (Icc (a i) (b i) ∩ f i ⁻¹' {t}).encard := by
  classical
  let R := {p : Circle × Circle | α p.1 = β p.2}
  choose i u hu hPhase hFibre using fun p : R => hCover p.1.2 ⟨p.1.1, p.2⟩
  let E (p : R) : ι × ℝ := (i p, (u p : ℝ))
  have hInj : Injective E := by
    intro p q h
    have hU : u p = u q := Subtype.ext (congrArg Prod.snd h)
    have hSecond : p.1.2 = q.1.2 :=
      (hPhase p).symm.trans ((congrArg unitToCircle hU).trans (hPhase q))
    have hFirst : p.1.1 = q.1.1 := hα (p.2.trans ((congrArg β hSecond).trans q.2.symm))
    exact Subtype.ext (Prod.ext hFirst hSecond)
  let S (j : ι) := Icc (a j) (b j) ∩ f j ⁻¹' {t}
  let Q (j : ι) := (fun x : ℝ => (j, x)) '' S j
  have hRange : range E ⊆ ⋃ j, Q j := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.2 ⟨i p, (u p : ℝ), ⟨hu p, hFibre p⟩, rfl⟩
  calc
    R.encard = (range E).encard := by rw [hInj.encard_range, ENat.card_coe_set_eq]
    _ ≤ (⋃ j, Q j).encard := encard_mono hRange
    _ ≤ ∑ j, (Q j).encard := encard_iUnion_le_of_fintype Q
    _ = ∑ j, (S j).encard := Finset.sum_congr rfl fun j _ =>
      (show Injective (fun x : ℝ => (j, x)) from fun _ _ h => congrArg Prod.snd h).encard_image _

end Thurston

