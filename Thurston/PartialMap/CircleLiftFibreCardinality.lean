module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Thurston.PartialMap.ClosedLiftHomotopy

@[expose] public section

open Set Function

noncomputable section

namespace Thurston

/-- The solutions of z^d = 1 on the circle are the d-th roots of unity
viewed in the group of units of the circle. -/
private def circlePowerOneEquivRoots (d : ℕ) :
    {z : Circle // z ^ d = 1} ≃ rootsOfUnity d Circle where
  toFun z := ⟨toUnits z.1, by
    rw [mem_rootsOfUnity]
    apply Units.ext
    simpa using z.2⟩
  invFun z := ⟨(z.1 : Circle), by
    have heq := z.2
    rw [mem_rootsOfUnity] at heq
    simpa using congrArg (fun u : Circleˣ => (u : Circle)) heq⟩
  left_inv z := Subtype.ext rfl
  right_inv z := by
    apply Subtype.ext
    apply Units.ext
    rfl

/-- An injectively parametrised degree-d lift has exactly d points over
the target basepoint. The finiteness conclusion is explicit. -/
theorem finite_fibre_of_parametrised_circle_lift
    {S T : Type*} {p : S → T} {γ : Circle → S} {β : Circle → T}
    (hγ : Injective γ) (hβ : Injective β) {d : ℕ} (hd : 0 < d)
    (hProj : ∀ z, p (γ z) = β (z ^ d)) :
    Finite {x : S // x ∈ range γ ∧ p x = β 1} ∧
      Nat.card {x : S // x ∈ range γ ∧ p x = β 1} = d := by
  let : NeZero d := ⟨hd.ne'⟩
  let lift (z : {z : Circle // z ^ d = 1}) : {x : S // x ∈ range γ ∧ p x = β 1} :=
    ⟨γ z, mem_range_self (z : Circle), by rw [hProj, z.property]⟩
  have hBijective : Bijective lift := by
    constructor
    · intro x y h
      exact Subtype.ext (hγ (congrArg Subtype.val h))
    · intro x
      obtain ⟨z, hz⟩ := x.property.1
      have heq : z ^ d = 1 := hβ (calc
        β (z ^ d) = p (γ z) := (hProj z).symm
        _ = p x := congrArg p hz
        _ = β 1 := x.property.2)
      exact ⟨⟨z, heq⟩, Subtype.ext hz⟩
  let e := (circlePowerOneEquivRoots d).symm.trans (Equiv.ofBijective lift hBijective)
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle d)⟩


/-- The geometric transition weight uses the cardinality of a finite
fibre of the chosen closed lift. -/
theorem ClosedCircleLift.finite_fibre
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} {β : C(Circle, X)} (L : ClosedCircleLift p β) (hβ : Injective β) :
    Finite {x : E // x ∈ range L.loop ∧ p x = β 1} ∧
      Nat.card {x : E // x ∈ range L.loop ∧ p x = β 1} = L.degree :=
  finite_fibre_of_parametrised_circle_lift L.simple hβ L.degree_pos
    (fun z => by simpa [circlePower] using L.projection z)

end Thurston
