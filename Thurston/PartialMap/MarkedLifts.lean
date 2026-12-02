module

public import Thurston.Cylinder.CompositePullback
public import Thurston.PartialMap.IterateFactor
public import Thurston.PartialMap.ClosedLiftHomotopy

@[expose] public section

/-! # Carrying closed lifts between the original and pulled-back markings -/

open Set Function SurfaceDynamics

noncomputable section

namespace Thurston

namespace ClosedCircleLift

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace E'] [TopologicalSpace X'] {p : E → X} {p' : E' → X'}
  {β : C(Circle, X)}

/-- Conjugating a covering by the domain and target markings transports the
parametrised closed lift and preserves its degree. -/
def mapHomeomorph (L : ClosedCircleLift p β) (T : E ≃ₜ E') (U : X ≃ₜ X')
    (h : p' ∘ T = U ∘ p) : ClosedCircleLift p' ((U : C(X, X')).comp β) where
  loop := (T : C(E, E')).comp L.loop
  simple := T.injective.comp L.simple
  degree := L.degree
  degree_pos := L.degree_pos
  projection z := by
    change p' (T (L.loop z)) = U (β (circlePower (L.degree : ℤ) z))
    exact (congrFun h (L.loop z)).trans (congrArg U (L.projection z))

theorem range_mapHomeomorph (L : ClosedCircleLift p β) (T : E ≃ₜ E') (U : X ≃ₜ X')
    (h : p' ∘ T = U ∘ p) : range (L.mapHomeomorph T U h).loop = T '' range L.loop := by
  change range ((T : E → E') ∘ L.loop) = _
  rw [range_comp]

end ClosedCircleLift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : LocalMap S}

/-- The regular iterate domain in the original marking is homeomorphic to the
corresponding domain on the pulled-back surface. -/
def markedRegularIterateEquiv (A : Set S) (M : ℕ → MarkedStructure S) (k : ℕ) :
    f.regularIterateDomain A k ≃ₜ compDomain f A M k :=
  (f.regularIterateDomainEquiv A k).trans (compDomainEquiv M k).symm

@[simp]
theorem markedRegularIterateEquiv_coe (A : Set S) (M : ℕ → MarkedStructure S) (k : ℕ)
    (x : f.regularIterateDomain A k) :
    (markedRegularIterateEquiv A M k x : (M k).carrier) = (M k).marking (x : S) := rfl

/-- The marked composite endpoint map is conjugate to the original regular iterate. -/
theorem markedRegularIterateEquiv_comm (A : Set S) (M : ℕ → MarkedStructure S) (k : ℕ) :
    (MapsTo.restrict (compMap f M k) (compDomain f A M k) _ (mapsTo_compMap M k))
      ∘ markedRegularIterateEquiv A M k =
    complEquiv (M 0) A ∘ f.regularIterateMap A k := by
  funext x
  apply Subtype.ext
  change compMap f M k ((M k).marking x) = (M 0).marking (f.totalize^[k] x)
  simp [compMap]

end Thurston

