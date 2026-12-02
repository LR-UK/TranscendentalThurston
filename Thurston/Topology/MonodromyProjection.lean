module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Projecting the endpoint of a lifted covering path -/

open Set Function unitInterval
noncomputable section

namespace Thurston

/-- A map over the base sends the monodromy endpoint in one covering to
the monodromy endpoint in the other covering. -/
theorem monodromy_projection
    {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
    {p : E → X} {q : F → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (P : C(F, E)) (hP : p ∘ P = q) {x y : X} (g : Path.Homotopic.Quotient x y)
    (e : q ⁻¹' {x}) :
    P (hq.monodromy g e : F) =
      (hp.monodromy g (⟨P (e : F), (congrFun hP e).trans e.2⟩ : p ⁻¹' {x}) : E) := by
  obtain ⟨γ⟩ := g
  let L := hq.liftPath γ e (γ.source.trans e.2.symm)
  have hL : p ∘ P.comp L = γ := by
    funext t
    exact (congrFun hP (L t)).trans (congrFun (hq.liftPath_lifts ..) t)
  have he : P.comp L 0 = P (e : F) :=
    congrArg P (hq.liftPath_zero ..)
  have heq := hp.monodromy_eq_apply_one
    (e := (⟨P (e : F), (congrFun hP e).trans e.2⟩ : p ⁻¹' {x})) hL he
  change P (L 1) = _
  exact heq.symm

end Thurston
