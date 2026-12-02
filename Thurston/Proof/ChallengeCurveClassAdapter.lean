module

public import Thurston.Proof.PublicDefinitions
public import Thurston.Foliation.Basic

@[expose] public section

open Set Function

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]
variable (A : Finset S)

abbrev PublicCurveRep (A : Finset S) :=
  {γ : C(Circle, ↥((A : Set S)ᶜ)) // EssentialCurve γ}

def toNativeCurve (γ : PublicCurveRep A) : Thurston.CurveRep A :=
  ⟨γ.1, γ.2.1, γ.2.2.1, γ.2.2.2⟩

def fromNativeCurve (γ : Thurston.CurveRep A) : PublicCurveRep A :=
  ⟨γ.loop, γ.simple, γ.essential, γ.nonperipheral⟩

/-- The two curve quotients have the same essential representatives and
the same unoriented free homotopy relation. -/
def curveClassEquiv : CurveClass surfacePredicates (A : Set S) ≃ Thurston.SimpleClass A where
  toFun := Quot.lift
    (fun γ : PublicCurveRep A => Quotient.mk _ (toNativeCurve A γ))
    (fun _ _ h => Quotient.sound h)
  invFun := Quotient.lift
    (fun γ : Thurston.CurveRep A => Quot.mk
      (fun x y : PublicCurveRep A => SameCurveClass x.1 y.1) (fromNativeCurve A γ))
    (fun _ _ h => Quot.sound h)
  left_inv := Quot.ind fun γ => by cases γ; rfl
  right_inv := Quotient.ind fun γ => by cases γ; rfl

/-- Counting intersection pairs in the public quotient gives the same
number as taking the native infimum over the two classes. -/
theorem geometricIntersection_eq_native
    (α β : CurveClass surfacePredicates (A : Set S)) :
    geometricIntersection surfacePredicates α β = (curveClassEquiv A α).int (curveClassEquiv A β) := by
  induction α using Quot.ind with
  | mk a =>
  induction β using Quot.ind with
  | mk b =>
    change geometricIntersection surfacePredicates (curveClass surfacePredicates a.1 a.2)
      (curveClass surfacePredicates b.1 b.2) = Thurston.loopInt a.1 b.1
    apply le_antisymm
    · apply le_iInf
      intro γ
      apply le_iInf
      intro hγ
      apply le_iInf
      intro δ
      apply le_iInf
      intro hδ
      exact sInf_le ⟨a.1, b.1, a.2, b.2, rfl, rfl, γ, δ, hγ, hδ, rfl⟩
    · apply le_sInf
      rintro k ⟨a', b', ha', hb', ha, hb, γ, δ, hγ, hδ, rfl⟩
      have ha₁ : Thurston.UnorientedHomotopic a' a.1 :=
        Quotient.exact (congrArg (curveClassEquiv A) ha)
      have hb₁ : Thurston.UnorientedHomotopic b' b.1 :=
        Quotient.exact (congrArg (curveClassEquiv A) hb)
      have hγ' : Thurston.UnorientedHomotopic γ a' := hγ
      have hδ' : Thurston.UnorientedHomotopic δ b' := hδ
      have hγa : γ ∈ Thurston.loopClass a.1 := hγ'.trans ha₁
      have hδb : δ ∈ Thurston.loopClass b.1 := hδ'.trans hb₁
      unfold Thurston.loopInt
      exact iInf₂_le_of_le γ hγa (iInf₂_le δ hδb)

end TranscendentalThurston

