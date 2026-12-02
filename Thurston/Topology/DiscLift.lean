module

public import Thurston.Topology.NullhomotopicLift
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Thurston.PartialMap.ClosedLift

@[expose] public section

/-! # Lifting embedded discs through coverings (capping, unbranched case)

The stage-1 capping statement "a finite closed lift of an inessential circle bounds a disc" in the
unbranched case. Let `p : E → B` be a covering and `Φ : D̄ → B` a closed disc (`D̄` the closed unit
disc). Then:

* `IsCoveringMap.existsUnique_closedDisc_lift`: `Φ` lifts uniquely through any point over
  `Φ(a₀)`. The closed disc is simply connected and locally path-connected (convex).
* `IsCoveringMap.injective_closedDisc_lift`: if `Φ` is injective, so is every lift.
* `IsCoveringMap.boundary_lift_eq`: every closed lift of the boundary loop is the boundary of a
  lifted disc, embedded when `Φ` is an embedding.
* `IsCoveringMap.closedLiftDegree_boundary`: the boundary loop has closed lifts of degree one
  through every point of the fibre (`closedLiftDegree` of `Thurston/PartialMap/ClosedLift.lean`).

For a branched cover of `X` whose branch values lie in the marks `A`, apply this to the covering
over `X ∖ A` and a disc in `X ∖ A` from Theorem 1.7 (`IsHoloDiscCover.exists_embedded_disc`).
-/

open Set Metric

noncomputable section

namespace Thurston

/-- The closed unit disc in `ℂ`. -/
abbrev ClosedDisc : Type := closedBall (0 : ℂ) 1

instance : ContractibleSpace ClosedDisc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

instance : SimplyConnectedSpace ClosedDisc := SimplyConnectedSpace.ofContractible _

instance : LocallyPathConnectedSpace ClosedDisc :=
  (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace

/-- The boundary embedding of the circle into the closed disc. -/
def circleToDisc : C(Circle, ClosedDisc) :=
  ⟨fun t => ⟨(t : ℂ), by simp⟩, by fun_prop⟩

/-- The point `1` of the closed disc. -/
def ClosedDisc.one : ClosedDisc := ⟨1, by simp⟩

theorem circleToDisc_one : circleToDisc 1 = ClosedDisc.one := rfl

namespace IsCoveringMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (cov : IsCoveringMap p)
include cov

/-- **Discs lift uniquely through coverings.** -/
theorem existsUnique_closedDisc_lift (Φ : C(ClosedDisc, B)) (a₀ : ClosedDisc) (e₀ : E)
    (he : p e₀ = Φ a₀) : ∃! Ψ : C(ClosedDisc, E), Ψ a₀ = e₀ ∧ p ∘ Ψ = Φ :=
  cov.existsUnique_continuousMap_lifts Φ a₀ e₀ he

/-- **Lifts of embedded discs are embedded.** -/
theorem injective_closedDisc_lift {Φ : C(ClosedDisc, B)} (hΦ : Function.Injective Φ)
    {Ψ : C(ClosedDisc, E)} (hΨ : p ∘ Ψ = Φ) : Function.Injective Ψ := fun x y h =>
  hΦ (by rw [← hΨ]; simp [h])

/-- **Every lift of the boundary of a disc bounds a lifted disc.** Let `γ̃` be a lift of the
boundary loop `t ↦ Φ(t)` of a disc `Φ`. Then there is a lift `Ψ` of `Φ` with `γ̃ = Ψ` on the
boundary, so `γ̃` is closed (a loop on `Circle`) and bounds `Ψ`; if `Φ` is injective, `Ψ` is
injective. Closedness of the lifts is `closedLiftDegree_boundary`. -/
theorem boundary_lift_eq (Φ : C(ClosedDisc, B)) (γt : C(Circle, E))
    (hγt : ∀ t, p (γt t) = Φ (circleToDisc t)) :
    ∃ Ψ : C(ClosedDisc, E), p ∘ Ψ = Φ ∧ ∀ t, Ψ (circleToDisc t) = γt t := by
  obtain ⟨Ψ, ⟨hΨ1, hΨ⟩, -⟩ := existsUnique_closedDisc_lift cov Φ ClosedDisc.one (γt 1)
    (by rw [hγt, circleToDisc_one])
  refine ⟨Ψ, hΨ, fun t => ?_⟩
  have hn : (Φ.comp circleToDisc).Nullhomotopic := by
    simpa using ((id_nullhomotopic ClosedDisc).comp_left circleToDisc).comp_right Φ
  obtain ⟨_, -, huniq⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (A := Circle) (f := Φ.comp circleToDisc) (a₀ := 1) (e₀ := γt 1) (hγt 1)
    (by rw [range_map_eq_bot_of_nullhomotopic hn]; exact bot_le)
  have h1 := huniq (Ψ.comp circleToDisc) ⟨by simp [circleToDisc_one, hΨ1], by
    ext t; simp [← hΨ]⟩
  have h2 := huniq γt ⟨rfl, by ext t; simp [hγt]⟩
  exact congrFun (congrArg DFunLike.coe (h1.trans h2.symm)) t

/-- The trivial loop class has closed lifts of degree one. -/
theorem closedLiftDegree_one {x : B} (e : p ⁻¹' {x}) : IsCoveringMap.closedLiftDegree cov 1 e = 1 := by
  unfold IsCoveringMap.closedLiftDegree
  rw [map_one]
  exact Function.minimalPeriod_id

/-- **The boundary of a disc has closed lifts of degree one.** Every loop class `g` at `1` on the
circle maps, under the boundary of a disc `Φ`, to the trivial class, so its lift through any
point of the fibre closes after one turn. -/
theorem closedLiftDegree_boundary (Φ : C(ClosedDisc, B)) (g : FundamentalGroup Circle 1)
    (e : p ⁻¹' {Φ.comp circleToDisc 1}) :
    IsCoveringMap.closedLiftDegree cov (FundamentalGroup.map (Φ.comp circleToDisc) 1 g) e = 1 := by
  have hn : (Φ.comp circleToDisc).Nullhomotopic := by
    simpa using ((id_nullhomotopic ClosedDisc).comp_left circleToDisc).comp_right Φ
  have h1 : FundamentalGroup.map (Φ.comp circleToDisc) 1 g = 1 := by
    have := range_map_eq_bot_of_nullhomotopic hn 1
    rw [MonoidHom.range_eq_bot_iff] at this
    rw [this]; rfl
  rw [h1]
  exact IsCoveringMap.closedLiftDegree_one cov e

end IsCoveringMap

end Thurston
