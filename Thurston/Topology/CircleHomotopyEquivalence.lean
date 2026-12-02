module

public import Thurston.Foliation.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Circle.FreeLoop

@[expose] public section

/-! # The unoriented homotopy class of a circle homotopy equivalence -/

open Set Function Topology TauCeti unitInterval
open scoped ContinuousMap

namespace Thurston

/-- A circle homotopy equivalence sends the fundamental-group
generator to a generator, so its degree is one or minus one. -/
theorem circleDegree_eq_one_or_neg_one_of_homotopyEquiv (E : Circle ≃ₕ Circle) :
    E.toFun.circleDegree = 1 ∨ E.toFun.circleDegree = -1 := by
  let P := E.toFun.toBasedLoop
  let H := FundamentalGroup.map E.toFun (1 : Circle)
  have hH : Surjective H := (E.fundamentalGroup_map_bijective 1).2
  have hP : Circle.expLoop.map E.toFun.continuous = P := by
    apply Path.ext
    funext t
    change E.toFun (Circle.expLoop t) = E.toFun.toBasedLoop t
    rw [ContinuousMap.toBasedLoop_apply, Circle.expLoop_apply, unitToCircle_apply]
  have hMap : H (FundamentalGroup.fromPath (.mk Circle.expLoop)) =
      FundamentalGroup.fromPath (.mk P) := by
    change FundamentalGroup.map E.toFun 1 _ = _
    rw [FundamentalGroup.map_fromPath, hP]
  have hZ : Subgroup.zpowers (FundamentalGroup.fromPath (.mk P)) = ⊤ := by
    rw [← hMap, ← MonoidHom.map_zpowers, Circle.zpowers_fromPath_expLoop,
      Subgroup.map_top_of_surjective _ hH]
  have hUnit := (Circle.zpowers_fromPath_eq_top_iff P).1 hZ
  change IsUnit (Circle.degree E.toFun.toBasedLoop) at hUnit
  rw [Circle.degree_toBasedLoop] at hUnit
  exact Int.isUnit_iff.1 hUnit

/-- Every circle map is homotopic to the power map of its degree. -/
theorem homotopic_circlePower_of_circleDegree (f : C(Circle, Circle)) :
    f.Homotopic (Circle.freeLoopHomotopyEquiv.symm (f.circleDegree, (1 : Circle))) := by
  let E := Circle.freeLoopHomotopyEquiv
  obtain ⟨H⟩ := E.left_inv
  let F : C(Circle, Circle) := E.symm (f.circleDegree, f 1)
  have hF : E.symm.toFun.comp E.toFun f = F := by
    change E.symm (Circle.freeLoopHomotopyEquiv f) = F
    rw [Circle.freeLoopHomotopyEquiv_apply]
  have h₁ : F.Homotopic f := by
    refine ⟨{ toFun := fun p => H (p.1, f) p.2
              continuous_toFun := continuous_eval.comp (((H.continuous.comp
                (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · exact congrArg (fun g : C(Circle, Circle) => g x) ((H.map_zero_left f).trans hF)
    · exact congrArg (fun g : C(Circle, Circle) => g x) (H.map_one_left f)
  let P := PathConnectedSpace.somePath (f 1) 1
  have h₂ : F.Homotopic (E.symm (f.circleDegree, (1 : Circle))) := by
    refine ⟨{ toFun := fun p => E.symm (f.circleDegree, P p.1) p.2
              continuous_toFun := continuous_eval.comp ((E.symm.toFun.continuous.comp
                (continuous_const.prodMk (P.continuous.comp continuous_fst))).prodMk continuous_snd)
              map_zero_left := by simp [F, P]
              map_one_left := by simp [P] }⟩
  exact h₁.symm.trans h₂

/-- Up to reversing one circle, a homotopy equivalence of the circle
is freely homotopic to the identity. -/
theorem unorientedHomotopic_id_of_circleHomotopyEquiv (E : Circle ≃ₕ Circle) :
    UnorientedHomotopic E.toFun (ContinuousMap.id Circle) := by
  have h := homotopic_circlePower_of_circleDegree E.toFun
  rcases circleDegree_eq_one_or_neg_one_of_homotopyEquiv E with hdeg | hdeg
  · left
    rw [hdeg] at h
    convert h using 1
    ext t
    simp
  · right
    rw [hdeg] at h
    convert h using 1
    ext t
    simp [reverseLoop]

end Thurston
