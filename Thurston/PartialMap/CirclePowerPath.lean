module

public import Thurston.PartialMap.SimpleCircleLift
public import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

/-! # The based path of a parametrised power of a circle -/

open scoped unitInterval

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X]

/-- An explicit representative of the element traversing the circle map `d` times. -/
def circleTurnsPath (β : C(Circle, X)) (d : ℕ) : Path (β 1) (β 1) :=
  ⟨β.comp ((circlePower (d : ℤ)).comp TauCeti.unitToCircle), by simp [circlePower],
    by simp [circlePower]⟩

theorem circleTurnsPath_apply (β : C(Circle, X)) (d : ℕ) (t : I) :
    circleTurnsPath β d t = β (circlePower (d : ℤ) (TauCeti.unitToCircle t)) := rfl

/-- Traversing the circle map `d` times gives the `d`-th power of its class. -/
theorem circleLoopClass_pow_eq (β : C(Circle, X)) (d : ℕ) :
    (circleLoopClass β ^ d).toPath = .mk (circleTurnsPath β d) := by
  let T := AddCircle (1 : ℝ)
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let g : ℤ → FundamentalGroup T (0 : T) :=
    fun n => .fromPath (.mk (AddCircle.zsmulLoop 1 0 n))
  have hg (n : ℤ) : AddCircle.windingNumber (g n) = n :=
    AddCircle.windingNumber_zsmulLoop 0 n
  have hpow : (g 1) ^ d = g d := by
    apply (AddCircle.windingNumberIso (0 : T)).injective
    apply Multiplicative.toAdd.injective
    simp only [map_pow, toAdd_pow]
    change d • AddCircle.windingNumber (g 1) = AddCircle.windingNumber (g d)
    rw [hg, hg, nsmul_eq_mul, mul_one]
  let B : C(T, X) := β.comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩
  have h₀ : B 0 = β 1 := by simp [B]
  let Φ := FundamentalGroup.mapOfEq B h₀
  have hΦ (n : ℕ) : Φ (g n) = .fromPath (.mk (circleTurnsPath β n)) := by
    rw [show Φ (g n) = _ from FundamentalGroup.mapOfEq_apply B h₀ (g n)]
    change FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 (n : ℤ))).map B).cast
        h₀.symm h₀.symm) = _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 2
    ext t
    change β (AddCircle.toCircle (AddCircle.zsmulLoop 1 0 (n : ℤ) t)) =
      β (circlePower (n : ℤ) (TauCeti.unitToCircle t))
    rw [AddCircle.zsmulLoop_apply, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
      AddCircle.toCircle_apply_mk, TauCeti.unitToCircle_apply, circlePower_exp]
    congr 2
    push_cast
    simp [zsmul_eq_mul]
    ring
  have hΦ₁ : Φ (g 1) = circleLoopClass β := by
    refine (hΦ (1 : ℕ)).trans ?_
    unfold circleLoopClass
    congr 2
    ext t
    simp [circleTurnsPath_apply, circlePower]
  have h := congrArg Φ hpow
  rw [map_pow, hΦ₁, hΦ d] at h
  exact congrArg FundamentalGroup.toPath h

end Thurston

